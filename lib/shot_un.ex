defmodule ShotUn do
  @moduledoc """
  Higher-order unification for the data structures and semantics of
  [ShotDs](https://hexdocs.pm/shot_ds/readme.html).

  Three algorithms are available:

    * `unify/3` (default) — depth-bounded *pre-unification* (Huet 1975):
      handles arbitrary higher-order problems but is a semi-decision
      procedure; flex-flex pairs are returned as constraints.
    * `pattern_unify/2` — *Miller pattern unification* (Miller 1991): a
      decidable, unitary fragment in which every flex variable is applied
      only to distinct bound variables. Returns at most one MGU.
    * `match/2` — *Huet second-order matching*: the right-hand side is
      ground, every variable in the problem has type of order ≤ 2.
      Returns the complete (lazy) stream of matchers without a depth
      bound.

  `unify/3` accepts a `:strategy` option (`:pre_unification`, `:auto`,
  `:pattern`, `:matching`). With `:auto`, the problem is inspected and
  routed to the most specific decidable algorithm it falls into:

    * if every pair is a pattern → `pattern_unify/2`,
    * otherwise if it satisfies the matching precondition → `match/2`,
    * otherwise pre-unification.

  See `ShotUn.Pattern`, `ShotUn.Matching` and `ShotUn.Fragment` for
  details on the individual algorithms and the fragment classifiers.

  ## Pre-unification

  What needs no choice is done first: rigid-rigid pairs are decomposed, a
  variable is bound to a term it does not occur in, and pairs with a
  variable at a head are postponed. The search branches only when nothing
  else is left, and then on the oldest flex-rigid pair (imitation before
  the projections). Three clashes are found without search, each because
  no instance can make the two sides equal:

    * `X = t` where `X` occurs in `t` without arguments and below rigid
      heads only (an occurrence below another variable, or an applied one,
      is no clash: `X = f (F X)` is solvable);
    * a flex-rigid pair `λx̄. X s̄ = λx̄. h t̄` whose rigid side keeps, below
      rigid heads only, one of the `x̄` that occurs nowhere in `s̄`;
    * the usual clashes of rigid heads and of types.

  The depth of `unify/3` bounds the number of imitation and projection
  bindings on a branch (a state at depth 0 yields no solution). The stream
  does not say whether a branch was given up at the bound;
  `unify_deepening/2` does, and it chooses the bound itself.

  ## Visualisation

  Every public entry point accepts a `vis: true` option that wraps the
  result in a `{result, %ShotUn.Trace{}}` tuple. The trace is a tree of
  `ShotUn.Trace.Node` records covering only the paths from the initial
  state to a `:solution` leaf — failed branches and dead-end steps are
  pruned out before the tuple is returned. Render with
  `ShotUn.Trace.Mermaid.render/2`. When `vis: true` the search is
  materialised eagerly (the lazy `Stream` is consumed before the call
  returns) so that the trace is complete.
  """

  import Bitwise

  alias ShotDs.Util.Formatter
  alias ShotDs.Data.{Declaration, Substitution, Term}
  alias ShotDs.Stt.TermFactory, as: TF
  alias ShotDs.Stt.Semantics
  alias ShotUn.{Bindings, Fragment, Internal, Matching, Pattern, Tracer, UnifSolution}

  @typep term_pair :: {Term.term_id(), Term.term_id()}
  @typep search_state :: %{
           pairs: [term_pair()],
           substs: [Substitution.t()],
           postponed: [term_pair()],
           depth: non_neg_integer(),
           exact?: boolean(),
           trace_id: non_neg_integer() | nil
         }
  @typep step_t ::
           :fail
           | {:cut, search_state()}
           | {:solution, UnifSolution.t()}
           | {:branch, [search_state()]}
           | {:next, search_state()}

  @type strategy :: :pre_unification | :auto | :pattern | :matching

  @typedoc """
  How a search of `unify_deepening/2` ended:

    * `:complete` — the search space was exhausted and no branch was given
      up at the depth bound: the solutions are all pre-unifiers, and an
      empty list means that the problem is not unifiable;
    * `:limit_reached` — the search stopped after `:limit` solutions;
    * `:depth_exceeded` — branches were given up at `:max_depth`;
    * `:timed_out` — the `:timeout` expired.
  """
  @type status :: :complete | :limit_reached | :depth_exceeded | :timed_out

  @first_depth 6
  @max_depth 4096
  # The factor by which the bound grows from one round to the next. Since a
  # round goes on from the states the round before gave up (instead of
  # starting anew), a larger factor no longer saves repeated work; it only
  # decides how far the depth-first search goes down before the shallower
  # tree is done. Neither factor is better on every problem: with 4, a
  # unifier deep down in the first branches is found sooner (huet_lorentz_11,
  # 12, hol4m_ho_00061 of HOUL); with 2, one in a shallow tree behind deep
  # failing branches (gf_mul_004, gf_sumsq_02, huet_zhao_ex21). 2 is the
  # factor of release 0.2.3.
  @growth 2
  # The number of states given up at a bound that a round keeps to continue
  # from; beyond it the next round starts anew.
  @resume_cap 20_000
  # How long a search with a time limit runs in the calling process before
  # it goes on in a process of its own (see `hand_off/2`).
  @in_process_ms 10

  @doc """
  Solves a higher-order unification problem.

  Accepts a single term pair `{l, r}` or a list of pairs. `depth` is
  the search-depth budget for the pre-unification fragment; it is
  ignored by the matching and pattern strategies. `opts` accepts:

    * `:strategy` — one of `:pre_unification` (default), `:auto`,
      `:pattern`, `:matching`. See module docs for dispatch rules.
    * `:vis` — when `true`, returns `{stream, %ShotUn.Trace{}}` instead
      of a bare stream. Defaults to `false`.

  Returns a lazy `Stream` of `ShotUn.UnifSolution` structs, or — under
  `vis: true` — a `{stream, trace}` tuple in which the stream contains
  the same solutions but is fully materialised before the call returns.
  """
  @spec unify([term_pair()] | term_pair(), non_neg_integer(), keyword()) ::
          Enumerable.t(UnifSolution.t())
          | {Enumerable.t(UnifSolution.t()), ShotUn.Trace.t()}
  def unify(term_pairs, depth \\ 10, opts \\ [])

  def unify({t1, t2} = pair, depth, opts) when is_integer(t1) and is_integer(t2),
    do: unify([pair], depth, opts)

  def unify(term_pairs, depth, opts) when is_list(term_pairs) do
    strategy = Keyword.get(opts, :strategy, :pre_unification)
    vis? = Keyword.get(opts, :vis, false)

    resolved =
      case strategy do
        :auto -> resolve_auto(term_pairs)
        other when other in [:pre_unification, :pattern, :matching] -> other
        other -> raise ArgumentError, "unknown strategy: #{inspect(other)}"
      end

    dispatch(resolved, term_pairs, depth, vis?)
  end

  @doc """
  Pre-unification with a depth bound that grows: the search of `unify/3`
  is run with the bounds #{@first_depth}, #{@growth * @first_depth},
  #{@growth * @growth * @first_depth}, … until it ends without having given
  up a branch at the bound, has found `:limit` solutions, runs out of time,
  or has been run with `:max_depth`.

  A unifier that takes many bindings is found without a bound guessed for
  it, and one that takes few is found before the search goes deep
  elsewhere. A round goes on from the states the round before gave up at
  its bound (with `vis: true`, and beyond #{@resume_cap} such states, it
  starts anew); either way it is the search with its bound, and the solutions
  returned are those of the last round, in its order.

  Unlike `unify/3` this is eager and says how the search ended: it returns
  `{status, solutions}`, see `t:status/0`. `opts` accepts:

    * `:first_depth` — the first bound. Defaults to #{@first_depth}.
    * `:max_depth` — the largest bound tried. Defaults to #{@max_depth}. With
      `first_depth: d, max_depth: d` there is a single round, which is the
      search of `unify(pairs, d)` together with its status.
    * `:limit` — the number of solutions after which the search stops.
      Defaults to `:infinity`.
    * `:timeout` — milliseconds after which the search stops; it then
      returns the solutions of the round it was in or of the one before,
      whichever are more. Defaults to `:infinity`. The call returns at the
      time limit also when a single step of the search takes long: a search
      that has not ended after #{@in_process_ms} ms goes on in a process of
      its own (linked to the caller, with the caller's `:max_heap_size`),
      which is stopped at the time limit.
    * `:vis` — when `true`, returns `{{status, solutions}, trace}` with
      the trace of the last round.

  A problem whose search has no end, such as one with infinitely many
  pre-unifiers, needs a `:limit` or a `:timeout`.
  """
  @spec unify_deepening([term_pair()] | term_pair(), keyword()) ::
          {status(), [UnifSolution.t()]}
          | {{status(), [UnifSolution.t()]}, ShotUn.Trace.t()}
  def unify_deepening(term_pairs, opts \\ [])

  def unify_deepening({t1, t2} = pair, opts) when is_integer(t1) and is_integer(t2),
    do: unify_deepening([pair], opts)

  def unify_deepening(term_pairs, opts) when is_list(term_pairs) do
    opts =
      Keyword.validate!(opts,
        first_depth: @first_depth,
        max_depth: @max_depth,
        limit: :infinity,
        timeout: :infinity,
        vis: false
      )

    max_depth = Keyword.fetch!(opts, :max_depth)

    deadline = deadline(Keyword.fetch!(opts, :timeout))
    vis? = Keyword.fetch!(opts, :vis)

    bounds = %{
      max_depth: max_depth,
      limit: Keyword.fetch!(opts, :limit),
      deadline: deadline,
      yield_at: yield_at(deadline, vis?),
      report: nil,
      round: nil,
      vis?: vis?
    }

    TF.start_scratchpad()

    try do
      case deepen(term_pairs, min(Keyword.fetch!(opts, :first_depth), max_depth), nil, bounds) do
        {:yield, continuation} -> hand_off(continuation, bounds)
        result -> result
      end
    after
      TF.stop_scratchpad()
    end
  end

  @doc """
  Returns the (lazy) stream of all matchers σ such that σ(s) ≡_βη t for
  each pair `{s, t}`. With `vis: true`, returns `{stream, trace}`.
  Equivalent to `ShotUn.Matching.match/2`.
  """
  @spec match([term_pair()] | term_pair(), keyword()) ::
          Enumerable.t(UnifSolution.t())
          | {Enumerable.t(UnifSolution.t()), ShotUn.Trace.t()}
  def match(pairs, opts \\ []), do: Matching.match(pairs, opts)

  @doc """
  Returns `{:ok, %UnifSolution{}}` (or `:error`) for a problem in
  Miller's pattern fragment. With `vis: true`, returns
  `{result, trace}`. Equivalent to `ShotUn.Pattern.unify/2`.
  """
  @spec pattern_unify([term_pair()] | term_pair(), keyword()) ::
          {:ok, UnifSolution.t()}
          | :error
          | {{:ok, UnifSolution.t()} | :error, ShotUn.Trace.t()}
  def pattern_unify(pairs, opts \\ []), do: Pattern.unify(pairs, opts)

  ##############################################################################
  # STRATEGY DISPATCH
  ##############################################################################

  defp resolve_auto(pairs) do
    cond do
      Fragment.pattern_problem?(pairs) -> :pattern
      Fragment.matching_problem?(pairs) -> :matching
      true -> :pre_unification
    end
  end

  defp dispatch(:pre_unification, pairs, depth, false), do: pre_unification(pairs, depth)
  defp dispatch(:pre_unification, pairs, depth, true), do: pre_unification_with_vis(pairs, depth)
  defp dispatch(:pattern, pairs, _depth, false), do: pattern_stream(pairs)
  defp dispatch(:pattern, pairs, _depth, true), do: pattern_stream_with_vis(pairs)
  defp dispatch(:matching, pairs, _depth, false), do: Matching.match(pairs)
  defp dispatch(:matching, pairs, _depth, true), do: Matching.match(pairs, vis: true)

  defp pattern_stream(pairs) do
    Stream.unfold(:start, fn
      :start ->
        case Pattern.unify(pairs) do
          {:ok, sol} -> {sol, :done}
          :error -> nil
        end

      :done ->
        nil
    end)
  end

  defp pattern_stream_with_vis(pairs) do
    {result, trace} = Pattern.unify(pairs, vis: true)

    solutions =
      case result do
        {:ok, sol} -> [sol]
        :error -> []
      end

    {Stream.concat([solutions]), trace}
  end

  defp pre_unification_with_vis(pairs, depth) do
    Tracer.start()

    try do
      solutions = pre_unification(pairs, depth) |> Enum.to_list()
      {Stream.concat([solutions]), collect_trace()}
    after
      Tracer.stop()
    end
  end

  ##############################################################################
  # PRE-UNIFICATION ENGINE
  ##############################################################################

  defp pre_unification(term_pairs, depth) do
    Stream.resource(
      fn ->
        TF.start_scratchpad()
        initial_search(term_pairs, depth, false)
      end,
      fn {stack, scope} = acc ->
        case explore_branch(stack, false, :infinity) do
          {:solution, raw_solution, new_stack, _cut?} ->
            {[finish_solution(raw_solution, scope)], {new_stack, scope}}

          {:done, _cut?} ->
            {:halt, acc}
        end
      end,
      fn _acc ->
        TF.stop_scratchpad()
      end
    )
  end

  # The stack with the initial state, and the free variables of the problem:
  # a solution is restricted to these. `exact?` says whether the search has
  # to tell a branch given up at the depth bound from one that fails.
  defp initial_search(term_pairs, depth, exact?) do
    initial_scope = initial_scope(term_pairs)

    root_id =
      Tracer.record(nil, fn ->
        %{
          kind: :start,
          rule: :init,
          pairs: Tracer.format_pairs(term_pairs),
          substs: [],
          flex: [],
          depth: depth
        }
      end)

    initial_state = %{
      pairs: term_pairs,
      substs: [],
      postponed: [],
      depth: depth,
      exact?: exact?,
      trace_id: root_id
    }

    {[initial_state], initial_scope}
  end

  defp initial_scope(term_pairs) do
    for {l_id, r_id} <- term_pairs,
        id <- [l_id, r_id],
        fvar <- TF.get_term!(id).fvars,
        into: MapSet.new(),
        do: fvar
  end

  defp finish_solution(raw_solution, scope),
    do: raw_solution |> clean_solution(scope) |> commit_solution()

  ##############################################################################
  # GROWING DEPTH BOUND
  ##############################################################################

  defp deadline(:infinity), do: :infinity
  defp deadline(timeout), do: System.monotonic_time(:millisecond) + timeout

  # `before` is the round with the bound before `depth`, or `nil`. A round
  # is `{result, trace, record}`; `record` is `{bound, items}` with the
  # solutions and the states given up at the bound, in the order of the
  # search, or `nil` when the round cannot be continued.
  # A round that has run out of the time it may take in the calling process
  # (see `hand_off/2`) returns `{:yield, continuation}`.
  defp deepen(term_pairs, depth, before, bounds) do
    case bounded_round(term_pairs, depth, before, bounds) do
      {:yield, round_state} -> {:yield, {term_pairs, depth, before, round_state}}
      round -> after_round(term_pairs, depth, before, round, bounds)
    end
  end

  defp after_round(term_pairs, depth, before, round, bounds) do
    case round do
      {{:depth_exceeded, _solutions}, _trace, _record} when depth < bounds.max_depth ->
        deepen(term_pairs, min(max(@growth * depth, 1), bounds.max_depth), round, bounds)

      {{:timed_out, solutions}, _trace, _record} ->
        with_trace(more_solutions(before, solutions) || round, bounds)

      _ended ->
        with_trace(round, bounds)
    end
  end

  defp more_solutions({{_status, earlier}, trace, record}, solutions)
       when length(earlier) > length(solutions),
       do: {{:timed_out, earlier}, trace, record}

  defp more_solutions(_before, _solutions), do: nil

  defp with_trace({result, _trace, _record}, %{vis?: false}), do: result
  defp with_trace({result, trace, _record}, %{vis?: true}), do: {result, trace}

  # One search with the bound `depth`: its status, its solutions, under
  # `vis: true` its trace, and its record. The search with a larger bound
  # is the search with the smaller one in which each state given up at the
  # bound goes on with the difference as its depth: in the same order, the
  # solutions found before and the continued states give the solutions of
  # the larger bound. So a round continues the record of the round before
  # instead of starting anew; with `vis: true` it starts anew, for a trace
  # of the whole round.
  defp bounded_round(term_pairs, depth, before, %{vis?: vis?} = bounds) do
    if vis?, do: Tracer.start()

    try do
      {stack, pending, scope} = round_start(term_pairs, depth, before, vis?)
      record = if vis?, do: false, else: {0, []}

      case collect_solutions(stack, pending, scope, record, [], %{bounds | round: depth}) do
        {:yield, _search} = yielded ->
          yielded

        {result, record} ->
          {result, if(vis?, do: collect_trace()), kept_record(record, depth)}
      end
    after
      if vis?, do: Tracer.stop()
    end
  end

  # The stack to start from, the solutions and states of the round before
  # to go through, and the variables of the problem.
  defp round_start(term_pairs, depth, {_result, _trace, {bound, items}}, false),
    do: {[], resumed(items, depth - bound), initial_scope(term_pairs)}

  defp round_start(term_pairs, depth, _before, _vis?) do
    {stack, scope} = initial_search(term_pairs, depth, true)
    {stack, [], scope}
  end

  defp kept_record({_cuts, items}, depth), do: {depth, Enum.reverse(items)}
  defp kept_record(_record, _depth), do: nil

  defp resumed(items, extra) do
    Enum.map(items, fn
      {:cut, state} -> {:cut, %{state | depth: state.depth + extra}}
      solution -> solution
    end)
  end

  defp collect_trace,
    do: :pre_unification |> Tracer.collect() |> ShotUn.Trace.prune_to_solutions()

  # `pending` holds the solutions and states of the round before that are
  # still to be gone through, `record` those of this round (see
  # `add_cut/2`), `found` the solutions so far, the latest first. Returns
  # the result and the record.
  defp collect_solutions(_stack, _pending, _scope, record, found, %{limit: limit})
       when is_integer(limit) and length(found) >= limit,
       do: {{:limit_reached, Enum.reverse(found)}, record}

  defp collect_solutions([], [], _scope, record, found, _bounds) do
    status = if cut?(record), do: :depth_exceeded, else: :complete
    {{status, Enum.reverse(found)}, record}
  end

  defp collect_solutions([], [{:cut, state} | pending], scope, record, found, bounds),
    do: collect_solutions([state], pending, scope, record, found, bounds)

  defp collect_solutions([], [{:solution, solution} | pending], scope, record, found, bounds) do
    record = add_solution(record, solution)
    report(bounds, solution)
    collect_solutions([], pending, scope, record, [solution | found], bounds)
  end

  defp collect_solutions(stack, pending, scope, record, found, bounds) do
    case explore_branch(stack, record, bounds) do
      {:solution, raw_solution, new_stack, record} ->
        solution = finish_solution(raw_solution, scope)
        record = add_solution(record, solution)
        report(bounds, solution)
        collect_solutions(new_stack, pending, scope, record, [solution | found], bounds)

      {:done, record} ->
        collect_solutions([], pending, scope, record, found, bounds)

      {:yield, stack, record} ->
        {:yield, {stack, pending, scope, record, found}}

      :timeout ->
        {{:timed_out, Enum.reverse(found)}, nil}
    end
  end

  ##############################################################################
  # THE TIME LIMIT
  ##############################################################################

  # The time limit is checked before every step of the search, but a single
  # step can take long: a binding applied to large terms, or a solution
  # completed and committed. On problems whose terms grow during the search
  # such a step took seconds and the search returned up to tens of seconds
  # after the time limit. So a search with a time limit runs in the calling
  # process only for its first `@in_process_ms` ms (most searches end before, and
  # pay nothing for a process); then it goes on in a process of its own,
  # which takes the scratchpad with it, and the calling process waits for it
  # until the time limit. If the search has not ended by then, the process is
  # stopped and the call returns, as a search that ran out of time does, the
  # solutions of the round it was in or of the one before, whichever are
  # more. The search itself is the same, so is its result when it ends in
  # time. With `vis: true` the search stays in the calling process.
  defp yield_at(:infinity, _vis?), do: :infinity
  defp yield_at(_deadline, true), do: :infinity
  defp yield_at(_deadline, false), do: System.monotonic_time(:millisecond) + @in_process_ms

  @spec clock(:infinity | map()) :: :go | :yield | :timeout
  defp clock(:infinity), do: :go
  defp clock(%{deadline: :infinity, yield_at: :infinity}), do: :go

  # An integer is less than any atom, so `:infinity` is never reached.
  defp clock(%{deadline: deadline, yield_at: yield_at}) do
    now = System.monotonic_time(:millisecond)

    cond do
      now >= deadline -> :timeout
      now >= yield_at -> :yield
      true -> :go
    end
  end

  defp report(%{report: {pid, ref}, round: round}, solution),
    do: send(pid, {ref, :found, round, solution})

  defp report(_bounds, _solution), do: :ok

  # Continues the search in a process of its own (see above).
  defp hand_off(
         {_term_pairs, depth, before, {_stack, _pending, _scope, _record, found}} = continuation,
         bounds
       ) do
    caller = self()
    ref = make_ref()
    table = Process.get(:term_scratchpad)
    {:max_heap_size, heap} = Process.info(caller, :max_heap_size)

    {pid, monitor} =
      Process.spawn(fn -> go_on(table, continuation, bounds, caller, ref) end, [
        :link,
        :monitor,
        {:max_heap_size, heap}
      ])

    true = :ets.give_away(table, pid, ref)
    Process.delete(:term_scratchpad)

    # The solutions of each round so far, the latest round first, each list
    # the latest solution first; a round started before the one handed over
    # is known by its result.
    rounds = [{depth, found} | earlier_round(before)]
    await(pid, monitor, ref, rounds, bounds.deadline)
  end

  defp earlier_round({{_status, solutions}, _trace, _record}),
    do: [{:before, Enum.reverse(solutions)}]

  defp earlier_round(nil), do: []

  defp go_on(table, {term_pairs, depth, before, search}, bounds, caller, ref) do
    receive do
      {:"ETS-TRANSFER", ^table, ^caller, ^ref} -> Process.put(:term_scratchpad, table)
    end

    bounds = %{bounds | yield_at: :infinity, report: {caller, ref}, round: depth}

    message =
      try do
        {stack, pending, scope, record, found} = search
        {result, record} = collect_solutions(stack, pending, scope, record, found, bounds)
        round = {result, nil, kept_record(record, depth)}
        {ref, :done, after_round(term_pairs, depth, before, round, bounds)}
      catch
        kind, reason -> {ref, :raise, kind, reason, __STACKTRACE__}
      end

    send(caller, message)
  end

  defp await(pid, monitor, ref, rounds, deadline) do
    wait = max(deadline - System.monotonic_time(:millisecond), 0)

    receive do
      {^ref, :found, round, solution} ->
        rounds =
          case rounds do
            [{^round, found} | earlier] -> [{round, [solution | found]} | earlier]
            _ -> [{round, [solution]} | rounds]
          end

        await(pid, monitor, ref, rounds, deadline)

      {^ref, :done, result} ->
        Process.unlink(pid)
        Process.demonitor(monitor, [:flush])
        result

      {^ref, :raise, kind, reason, stacktrace} ->
        Process.unlink(pid)
        Process.demonitor(monitor, [:flush])
        :erlang.raise(kind, reason, stacktrace)

      {:DOWN, ^monitor, :process, ^pid, reason} ->
        exit(reason)
    after
      wait ->
        Process.unlink(pid)
        Process.exit(pid, :kill)
        Process.demonitor(monitor, [:flush])
        flush(ref)
        timed_out(rounds)
    end
  end

  defp timed_out([{_round, found} | earlier]) do
    solutions =
      case earlier do
        [{_before, more} | _] when length(more) > length(found) -> more
        _ -> found
      end

    {:timed_out, Enum.reverse(solutions)}
  end

  defp flush(ref) do
    receive do
      {^ref, :found, _, _} -> flush(ref)
      {^ref, :done, _} -> flush(ref)
      {^ref, :raise, _, _, _} -> flush(ref)
    after
      0 -> :ok
    end
  end

  # What the search keeps of the states given up at the depth bound: for
  # the stream of `unify/3` whether there was one (a boolean); for a round
  # of `unify_deepening/2` their number and, in the order of the search,
  # the states and the solutions (`{count, items}`, the latest first), or
  # `:overflow` beyond `@resume_cap` states.
  defp add_cut(record, _state) when is_boolean(record), do: true

  defp add_cut({cuts, items}, state) when cuts < @resume_cap,
    do: {cuts + 1, [{:cut, state} | items]}

  defp add_cut(_record, _state), do: :overflow

  defp add_solution({cuts, items}, solution), do: {cuts, [{:solution, solution} | items]}
  defp add_solution(record, _solution), do: record

  defp cut?(record) when is_boolean(record), do: record
  defp cut?({cuts, _items}), do: cuts > 0
  defp cut?(:overflow), do: true

  defp clean_solution(%{substitutions: substs, flex_pairs: flex}, initial_scope) do
    substs = resolve_substs(substs)
    normalized_substs = Enum.filter(substs, &MapSet.member?(initial_scope, &1.fvar))

    normalized_flex =
      Enum.map(flex, fn {l_id, r_id} ->
        {Semantics.subst!(substs, l_id), Semantics.subst!(substs, r_id)}
      end)

    %UnifSolution{substitutions: normalized_substs, flex_pairs: normalized_flex}
  end

  # The bindings of a state are kept as they were made, the latest first: a
  # new binding is not applied to the earlier ones. The pairs have every
  # binding applied as it is made, so a binding mentions no variable bound
  # before it, and the earlier ones are completed by the later ones only when
  # a solution (or a trace) needs them. Returns the same bindings in the same
  # order, each with all later ones applied, so that none mentions a bound
  # variable.
  @spec resolve_substs([Substitution.t()]) :: [Substitution.t()]
  defp resolve_substs(substs) do
    {resolved, _later} =
      List.foldl(substs, {[], []}, fn subst, {resolved, later} ->
        subst = %{subst | term_id: Semantics.subst!(later, subst.term_id)}
        {[subst | resolved], [subst | later]}
      end)

    Enum.reverse(resolved)
  end

  defp commit_solution(%UnifSolution{substitutions: substs, flex_pairs: flex}) do
    committed_substs =
      Enum.map(substs, fn subst ->
        %{subst | term_id: TF.commit_to_global!(subst.term_id)}
      end)

    committed_flex =
      Enum.map(flex, fn {l_id, r_id} ->
        {TF.commit_to_global!(l_id), TF.commit_to_global!(r_id)}
      end)

    %UnifSolution{substitutions: committed_substs, flex_pairs: committed_flex}
  end

  ##############################################################################
  # MAIN UNIFICATION LOGIC
  ##############################################################################

  # `record` keeps the states given up at the depth bound (see `add_cut/2`);
  # without one, the end of the search means that there are no further
  # solutions.
  # `clock` is `:infinity` or the bounds of `unify_deepening/2` (see
  # `clock/1`).
  @spec explore_branch([search_state()], record, :infinity | map()) ::
          {:solution, UnifSolution.t(), [search_state()], record}
          | {:done, record}
          | {:yield, [search_state()], record}
          | :timeout
        when record: term()
  defp explore_branch([], record, _clock), do: {:done, record}

  defp explore_branch([current | remaining] = stack, record, clock) do
    case clock(clock) do
      :timeout ->
        :timeout

      :yield ->
        {:yield, stack, record}

      :go ->
        case step(current) do
          :fail ->
            explore_branch(remaining, record, clock)

          {:cut, state} ->
            explore_branch(remaining, add_cut(record, state), clock)

          {:solution, solution} ->
            {:solution, solution, remaining, record}

          {:branch, new_branches} ->
            explore_branch(new_branches ++ remaining, record, clock)

          {:next, updated_state} ->
            explore_branch([updated_state | remaining], record, clock)
        end
    end
  end

  @spec step(search_state()) :: step_t()
  # A state at depth 0 yields no solution and does not branch. Where the
  # status of the search is asked for it is still simplified, so that a
  # clash there is a failure and not a branch given up; the stream of
  # `unify/3` has no use for the difference.
  defp step(%{depth: 0, exact?: false} = state), do: cut(state)

  # No pair is left to simplify. The pairs with a variable at a head were put
  # aside; a binding made since may have turned some of them into pairs
  # between rigid terms, and these come first. Then the search branches on
  # the oldest flex-rigid pair, and if there is none, the flex-flex pairs
  # are returned with the substitutions.
  defp step(%{pairs: [], postponed: postponed} = state) do
    case classify_postponed(postponed) do
      {[], [], flex_flex} ->
        solved(state, flex_flex)

      {[], flex_rigid, _flex_flex} ->
        oldest = List.last(flex_rigid)
        resume(oldest, %{state | postponed: List.delete(postponed, oldest)}, state)

      {rigid, _flex_rigid, _flex_flex} ->
        {:next, %{state | pairs: Enum.reverse(rigid), postponed: postponed -- rigid}}
    end
  end

  defp step(%{pairs: [{left_id, right_id} | rest]} = state) do
    if left_id == right_id do
      {:next,
       record_step(:trivial, %{state | pairs: rest}, fn -> Tracer.format_term(left_id) end)}
    else
      left = TF.get_term!(left_id)
      right = TF.get_term!(right_id)

      evaluate_pair(left, right, state, rest)
    end
  end

  # The bindings made since a flex-rigid pair was postponed may allow to
  # solve it without a choice; otherwise the search branches on it.
  # `origin` is the state with the pair still postponed, to be given up at
  # the depth bound.
  defp resume({l_id, r_id}, state, origin) do
    {flex, rigid} =
      case TF.get_term!(l_id) do
        %Term{head: %{kind: :fv}} = left -> {left, TF.get_term!(r_id)}
        right -> {TF.get_term!(r_id), right}
      end

    with :stuck <- simplify_flex_rigid(flex, rigid, state, []),
         do: branch({flex.id, rigid.id}, state, origin)
  end

  defp solved(%{depth: 0} = state, _flex_flex), do: cut(state)

  defp solved(%{substs: substs, trace_id: parent}, flex_flex) do
    _ =
      Tracer.record(parent, fn ->
        %{
          kind: :solution,
          rule: :solved,
          substs: Tracer.format_substs(resolve_substs(substs)),
          flex: Tracer.format_pairs(flex_flex)
        }
      end)

    {:solution, %UnifSolution{substitutions: substs, flex_pairs: flex_flex}}
  end

  # The state is given up at the depth bound; with a larger depth it is the
  # state the search goes on from.
  defp cut(%{trace_id: parent} = state) do
    _ = Tracer.record_fail(parent, :depth_exhausted)
    {:cut, state}
  end

  # Splits the postponed pairs, under the bindings made so far, into those
  # between rigid terms, the flex-rigid and the flex-flex ones; each list
  # keeps the order (the latest first). A pair that a binding has made
  # trivial is dropped.
  defp classify_postponed(postponed) do
    List.foldr(postponed, {[], [], []}, fn {l_id, r_id} = pair, {rigid, flex_rigid, flex_flex} ->
      case {l_id == r_id, TF.get_term!(l_id).head.kind, TF.get_term!(r_id).head.kind} do
        {true, _, _} -> {rigid, flex_rigid, flex_flex}
        {false, :fv, :fv} -> {rigid, flex_rigid, [pair | flex_flex]}
        {false, :fv, _} -> {rigid, [pair | flex_rigid], flex_flex}
        {false, _, :fv} -> {rigid, [pair | flex_rigid], flex_flex}
        {false, _, _} -> {[pair | rigid], flex_rigid, flex_flex}
      end
    end)
  end

  @spec evaluate_pair(Term.t(), Term.t(), search_state(), [term_pair()]) :: step_t()
  defp evaluate_pair(term_1, term_2, state, rest)

  # Case: incompatible types (we assume monotypes)
  defp evaluate_pair(%Term{type: t1}, %Term{type: t2}, state, _rest) when t1 != t2,
    do: fail(state, :type_mismatch, "#{Formatter.format!(t1)} vs #{Formatter.format!(t2)}")

  # Case: rigid-rigid (constants)
  defp evaluate_pair(
         %Term{head: %{kind: :co} = c} = left,
         %Term{head: %{kind: :co} = c} = right,
         state,
         rest
       ) do
    case Internal.decompose(left, right) do
      {:ok, new_pairs} ->
        {:next,
         record_step(:decompose_const, %{state | pairs: new_pairs ++ rest}, Formatter.format!(c))}

      :error ->
        fail(state, :no_decompose, "head=#{Formatter.format!(c)}")
    end
  end

  # Case: rigid-rigid (bound variables)
  defp evaluate_pair(
         %Term{head: %{kind: :bv} = left_head} = left,
         %Term{head: %{kind: :bv} = right_head} = right,
         state,
         rest
       ) do
    if Internal.same_bound_slot?(left, left_head, right, right_head) do
      case Internal.decompose(left, right) do
        {:ok, new_pairs} ->
          {:next, record_step(:decompose_bv, %{state | pairs: new_pairs ++ rest}, nil)}

        :error ->
          fail(state, :no_decompose)
      end
    else
      fail(state, :rigid_clash, "different bound-variable slots")
    end
  end

  # Case: flex-flex
  defp evaluate_pair(
         %Term{head: %{kind: :fv}} = left,
         %Term{head: %{kind: :fv}} = right,
         state,
         rest
       ),
       do: postpone(:flex_flex, {left.id, right.id}, state, rest)

  # Case: flex-rigid and rigid-flex. Imitation and projection are a choice,
  # so unless the pair can be solved without one it waits until no pair is
  # left that can be simplified.
  defp evaluate_pair(%Term{head: %{kind: :fv}} = flex, %Term{} = rigid, state, rest) do
    with :stuck <- simplify_flex_rigid(flex, rigid, state, rest),
         do: postpone(:flex_rigid, {flex.id, rigid.id}, state, rest)
  end

  defp evaluate_pair(%Term{} = rigid, %Term{head: %{kind: :fv}} = flex, state, rest) do
    with :stuck <- simplify_flex_rigid(flex, rigid, state, rest),
         do: postpone(:flex_rigid, {flex.id, rigid.id}, state, rest)
  end

  # Rest cases: incompatible rigid heads etc.
  defp evaluate_pair(_left, _right, state, _rest), do: fail(state, :rigid_clash)

  ##############################################################################
  # FURTHER HELPERS
  ##############################################################################

  # Records the step that led to `state` and returns the state with the id
  # of the recorded node. The work list shown is the pairs still to simplify
  # followed by the postponed flex-rigid pairs, the oldest first. `rule` and
  # `note` may be thunks, which are only called when tracing is active.
  defp record_step(rule, state, note) do
    new_id =
      Tracer.record(state.trace_id, fn ->
        {_rigid, flex_rigid, flex_flex} = classify_postponed(state.postponed)

        %{
          kind: :step,
          rule: force(rule),
          pairs: Tracer.format_pairs(state.pairs ++ Enum.reverse(flex_rigid)),
          substs: Tracer.format_substs(resolve_substs(state.substs)),
          flex: Tracer.format_pairs(flex_flex),
          depth: state.depth,
          note: force(note)
        }
      end)

    %{state | trace_id: new_id}
  end

  defp force(thunk) when is_function(thunk, 0), do: thunk.()
  defp force(value), do: value

  defp postpone(rule, {l_id, r_id} = pair, state, rest) do
    new_state = %{state | pairs: rest, postponed: [pair | state.postponed]}

    note = fn -> "deferred " <> Tracer.format_term(l_id) <> " =? " <> Tracer.format_term(r_id) end
    {:next, record_step(rule, new_state, note)}
  end

  defp apply_substitution(new_subst, state, rest_pairs) do
    apply_to = fn pairs ->
      Enum.map(pairs, fn {l_id, r_id} ->
        {Semantics.subst!(new_subst, l_id), Semantics.subst!(new_subst, r_id)}
      end)
    end

    %{
      state
      | substs: [new_subst | state.substs],
        pairs: apply_to.(rest_pairs),
        postponed: apply_to.(state.postponed)
    }
  end

  # What can be done with a flex-rigid pair without a choice: a step, or
  # `:stuck` when only imitation and projection are left.
  @spec simplify_flex_rigid(Term.t(), Term.t(), search_state(), [term_pair()]) ::
          step_t() | :stuck
  defp simplify_flex_rigid(%Term{head: var} = flex, rigid, state, rest) do
    case eta_variable(flex) do
      :error ->
        check_bound_variables(flex, rigid, state)

      {:ok, unused} ->
        cond do
          var not in rigid.fvars ->
            eliminate(var, unused, flex, rigid, state, rest)

          rigid_occurrence?(var, rigid) ->
            fail(state, :occurs, "#{Formatter.format!(var)} occurs in target")

          # The occurrence may be in an argument that a binding discards.
          true ->
            check_bound_variables(flex, rigid, state)
        end
    end
  end

  # The flex side is the variable itself (in η-long form), and it does not
  # occur in the rigid side: X = t is solved by binding X to t.
  defp eliminate(var, 0, _flex, rigid, state, rest), do: bind(var, rigid.id, state, rest)

  # λx̄ ȳ. X ȳ = λx̄ ȳ. t, where X does not use the binders x̄: if t does not
  # depend on x̄ either, this is X = λȳ. t. Dependence is read off the
  # syntax by opening both abstractions with fresh variables; if t depends
  # on x̄, the pair is left to the general rules.
  defp eliminate(_var, _unused, %Term{bvars: l_bvars}, %Term{bvars: r_bvars}, _state, _rest)
       when length(l_bvars) != length(r_bvars),
       do: :stuck

  defp eliminate(var, unused, flex, rigid, state, rest) do
    opened = Enum.map(flex.bvars, &Declaration.fresh_var(&1.type))
    body_id = TF.fold_apply!(rigid.id, Enum.map(opened, &TF.make_term/1))
    {dropped, kept} = Enum.split(opened, unused)
    body_fvars = TF.get_term!(body_id).fvars

    if Enum.any?(dropped, &(&1 in body_fvars)) do
      check_bound_variables(flex, rigid, state)
    else
      binding_id = List.foldr(kept, body_id, &TF.make_abstr_term!(&2, &1))
      bind(var, binding_id, state, rest)
    end
  end

  # λx̄. X s̄ = λx̄. h t̄ has no solution if the rigid side keeps, below rigid
  # heads only, one of the x̄ that occurs nowhere in s̄: the binding of X is
  # closed, so an instance of the flex side has no bound variable that its
  # arguments do not have, and an occurrence below rigid heads is in every
  # instance of the rigid side. Substitutions are applied to the pairs as
  # they are made, so the arguments are read as they stand.
  defp check_bound_variables(%Term{bvars: []}, _rigid, _state), do: :stuck

  # Not η-long on both sides (possible with type variables): no claim.
  defp check_bound_variables(%Term{bvars: l_bvars}, %Term{bvars: r_bvars}, _state)
       when length(l_bvars) != length(r_bvars),
       do: :stuck

  defp check_bound_variables(%Term{bvars: bvars} = flex, rigid, state) do
    all = (1 <<< length(bvars)) - 1
    lacking = all &&& bnot(loose_mask(flex.args, all))

    if lacking != 0 and keeps_any?(rigid, lacking),
      do:
        fail(
          state,
          :bvar_clash,
          "the rigid side keeps a bound variable the flex side cannot have"
        ),
      else: :stuck
  end

  # The bound variables of the enclosing binders that occur in the terms, as
  # a bit mask: bit i - 1 stands for the de Bruijn index i relative to these
  # terms, and `all` has the bits of all enclosing binders. A term is looked
  # at once for every number of binders above it (terms are shared), and
  # the search ends when all of them are found.
  @spec loose_mask([Term.term_id()], non_neg_integer()) :: non_neg_integer()
  defp loose_mask(ids, all) do
    {found, _seen} = collect_loose(ids, 0, all, {0, %{}})
    found
  end

  defp collect_loose(ids, above, all, acc) do
    Enum.reduce_while(ids, acc, fn id, {found, seen} = acc ->
      cond do
        found == all ->
          {:halt, acc}

        is_map_key(seen, {id, above}) ->
          {:cont, acc}

        true ->
          %Term{bvars: bvars, head: head, args: args} = TF.get_term!(id)
          below = above + length(bvars)
          found = found ||| (index_bit(head, below) &&& all)
          {:cont, collect_loose(args, below, all, {found, Map.put(seen, {id, above}, true)})}
      end
    end)
  end

  # The bit of a bound-variable head whose de Bruijn index reaches beyond
  # the `below` binders between it and the terms the search started from.
  defp index_bit(%{kind: :bv, name: index}, below) when index > below,
    do: 1 <<< (index - below - 1)

  defp index_bit(_head, _below), do: 0

  # Whether the rigid term has, below rigid heads only, one of its outer
  # bound variables in the mask `lacking`. A free variable at a head ends
  # the path.
  @spec keeps_any?(Term.t(), pos_integer()) :: boolean()
  defp keeps_any?(%Term{head: head, args: args}, lacking) do
    (index_bit(head, 0) &&& lacking) != 0 or keeps_any_in?(args, 0, lacking, %{}) == true
  end

  # Returns `true`, or the `{term, binders above}` already searched.
  defp keeps_any_in?([], _above, _lacking, seen), do: seen

  defp keeps_any_in?([id | ids], above, lacking, seen) do
    %Term{bvars: bvars, head: head, args: args} = TF.get_term!(id)
    below = above + length(bvars)

    cond do
      head.kind == :fv or is_map_key(seen, {id, above}) ->
        keeps_any_in?(ids, above, lacking, seen)

      (index_bit(head, below) &&& lacking) != 0 ->
        true

      true ->
        with seen when is_map(seen) <-
               keeps_any_in?(args, below, lacking, Map.put(seen, {id, above}, true)),
             do: keeps_any_in?(ids, above, lacking, seen)
    end
  end

  # Whether the term is a variable in η-long form, possibly below binders it
  # does not use: λx̄ ȳ. X ȳ, the head applied to exactly the innermost
  # binders in their order. Returns the number of the binders x̄.
  @spec eta_variable(Term.t()) :: {:ok, non_neg_integer()} | :error
  defp eta_variable(%Term{head: %{kind: :fv}, args: args, bvars: bvars}) do
    arity = length(args)
    unused = length(bvars) - arity
    innermost = Enum.to_list(arity..1//-1)

    if unused >= 0 and Enum.map(args, &Fragment.outer_bvar_index/1) == innermost,
      do: {:ok, unused},
      else: :error
  end

  # Whether `var` occurs in the rigid term without arguments (as λx̄ ȳ. X ȳ)
  # and below rigid heads only. An instance of the term then contains the
  # instance of the variable as a proper part, so the two are not equal:
  # X = f X has no solution. Below a variable, or applied, the occurrence
  # proves nothing: X = f (F X) and X = λy. y (X (λz. a)) have solutions.
  @spec rigid_occurrence?(Declaration.free_var_t(), Term.t()) :: boolean()
  defp rigid_occurrence?(var, %Term{args: args}) do
    {found?, _seen} = occurrence_in(args, var, %{})
    found?
  end

  # `seen` holds the terms already searched: terms are shared, and whether
  # a term is such an occurrence depends on the term alone.
  defp occurrence_in([], _var, seen), do: {false, seen}

  defp occurrence_in([id | ids], var, seen) do
    %Term{head: head, args: args, fvars: fvars} = term = TF.get_term!(id)

    cond do
      is_map_key(seen, id) or var not in fvars ->
        occurrence_in(ids, var, seen)

      head.kind == :fv ->
        if head == var and eta_variable(term) != :error,
          do: {true, seen},
          else: occurrence_in(ids, var, Map.put(seen, id, true))

      true ->
        with {false, seen} <- occurrence_in(args, var, Map.put(seen, id, true)),
             do: occurrence_in(ids, var, seen)
    end
  end

  defp bind(var, term_id, state, rest_pairs) do
    new_subst = Substitution.new(var, term_id)
    new_state = apply_substitution(new_subst, state, rest_pairs)
    {:next, record_step(:bind, new_state, fn -> Tracer.format_subst(new_subst) end)}
  end

  defp fail(state, rule) do
    _ = Tracer.record_fail(state.trace_id, rule)
    :fail
  end

  defp fail(state, rule, note) do
    _ = Tracer.record_fail(state.trace_id, rule, note)
    :fail
  end

  # Branches on a flex-rigid pair: generates the imitation/projection
  # bindings and returns one new state for each, carrying its own trace_id
  # pointing at the recorded child.
  #
  # A projection onto an argument whose head is rigid (a constant, or a bound
  # variable of the pair's binders) puts that head at the head of the flex
  # side; if it is not the rigid head, the next step is a clash, so the
  # projection is not generated. This is decided after the depth bound, so
  # that a state at the bound is given up as before and not failed.
  defp branch({flex_id, rigid_id} = pair, state, origin) do
    flex = TF.get_term!(flex_id)
    rigid = TF.get_term!(rigid_id)
    rigid_head = rigid.head

    binding_types = if rigid_head.kind == :co, do: [:imitation, :projection], else: [:projection]

    cond do
      not Bindings.candidate?(flex.head, rigid_head, binding_types) ->
        fail(state, :dead_end, "no #{Enum.join(binding_types, "/")} candidate matches goal type")

      state.depth == 0 ->
        cut(origin)

      true ->
        keep? = projection_filter(flex, rigid)

        case Bindings.generic_binding(flex.head, rigid_head, binding_types, keep?) do
          [] ->
            fail(state, :rigid_clash, "every projection puts another rigid head in front")

          substs ->
            {:branch, Enum.map(substs, &build_binding_branch(&1, state, pair, rigid_head))}
        end
    end
  end

  # Whether a projection onto the argument at a position can avoid a clash
  # with the rigid head: the argument's head is a variable, a bound variable
  # of its own binders (applied to the new arguments, it reduces away), or
  # the rigid head itself.
  defp projection_filter(%Term{bvars: l_bvars}, %Term{bvars: r_bvars})
       when length(l_bvars) != length(r_bvars),
       do: fn _ -> true end

  defp projection_filter(%Term{args: args}, %Term{head: rigid_head}) do
    args = List.to_tuple(args)

    fn i ->
      %Term{head: head, bvars: bvars} = TF.get_term!(elem(args, i))

      case head do
        %{kind: :fv} -> true
        %{kind: :bv, name: index} when index <= length(bvars) -> true
        %{kind: :bv, name: index} -> same_bound?(rigid_head, index - length(bvars))
        %{kind: :co} -> head == rigid_head
      end
    end
  end

  defp same_bound?(%{kind: :bv, name: index}, index), do: true
  defp same_bound?(_rigid_head, _index), do: false

  defp build_binding_branch(subst, state, pair, rigid_head) do
    branch_state =
      subst
      |> apply_substitution(state, [pair])
      |> Map.update!(:depth, &(&1 - 1))

    record_step(
      fn -> classify_binding(subst, rigid_head) end,
      branch_state,
      fn -> Tracer.format_subst(subst) end
    )
  end

  defp classify_binding(subst, rigid_head) do
    case TF.get_term!(subst.term_id) do
      %Term{head: head} when head == rigid_head -> :imitation
      _ -> :projection
    end
  end
end
