defmodule ShotUn.Internal do
  @moduledoc false
  # Shared helpers used by the pre-unification, matching and pattern
  # unification algorithms. State-agnostic: every function operates on
  # plain term IDs and returns plain term IDs or new pairs.

  alias ShotDs.Data.{Declaration, Term, Type}
  alias ShotDs.Stt.TermFactory, as: TF

  @typep term_pair :: {Term.term_id(), Term.term_id()}

  @doc """
  Decomposes a rigid-rigid pair of terms with matching head shapes into a
  list of new pairs by zipping their argument lists, wrapping each argument
  in the parent term's lambda binders so the resulting pairs are well-typed
  at the top level.
  """
  @spec decompose(Term.t(), Term.t()) :: {:ok, [term_pair()]} | :error
  def decompose(%Term{bvars: l_bvars, args: l_args}, %Term{bvars: r_bvars, args: r_args}) do
    if length(l_args) != length(r_args) do
      :error
    else
      l_wrapped = Enum.map(l_args, &wrap_in_bvars(&1, l_bvars))
      r_wrapped = Enum.map(r_args, &wrap_in_bvars(&1, r_bvars))
      {:ok, Enum.zip(l_wrapped, r_wrapped)}
    end
  end

  @doc """
  Wraps the given term in additional outer lambda binders, prepending them
  to the term's existing `:bvars` field. Returns the original term ID when
  no new binders are needed.

  Only the types of `new_bvars` are used. The binders of a term are named by
  their de Bruijn index as seen from the body, `[n, …, 2, 1]` from the
  outermost one inwards (this is how `ShotDs` builds abstractions), so the
  new outer binders are renamed `n, …, k + 1`, where `k` is the number of the
  term's own binders. Keeping their old names would give two binders the
  same name (both sides of a decomposed pair have binders named from 1), and
  `ShotDs` reads the names: `TF.primitive_term?/1`, and through it
  `ShotDs.Parser.unparse!/1`, would take `λx y. L y y`, stored as
  `λ[1, 1]. L 1 1`, for the η-expansion of `L`, and equal terms would not be
  shared.
  """
  @spec wrap_in_bvars(Term.term_id(), [Declaration.bound_var_t()]) :: Term.term_id()
  def wrap_in_bvars(term_id, []), do: term_id

  def wrap_in_bvars(term_id, new_bvars) do
    %Term{type: original_type} = term = TF.get_term!(term_id)

    combined_bvars = canonical_bvars(new_bvars ++ term.bvars)
    new_max_num = max(term.max_num, length(combined_bvars))

    new_bvar_types = Enum.map(new_bvars, & &1.type)
    new_type = Type.new(original_type, new_bvar_types)

    new_bvar_tvars =
      Enum.reduce(new_bvars, MapSet.new(), fn bv, acc ->
        MapSet.union(acc, Type.free_type_vars(bv.type))
      end)

    new_tvars = MapSet.union(term.tvars, new_bvar_tvars)

    wrapped_term = %Term{
      term
      | bvars: combined_bvars,
        type: new_type,
        max_num: new_max_num,
        tvars: new_tvars
    }

    TF.memoize(wrapped_term)
  end

  @doc """
  Renames a list of binders, outermost first, to their de Bruijn indices as
  seen from the body: `[n, …, 2, 1]`.
  """
  @spec canonical_bvars([Declaration.bound_var_t()]) :: [Declaration.bound_var_t()]
  def canonical_bvars(bvars) do
    n = length(bvars)
    bvars |> Enum.with_index() |> Enum.map(fn {bv, i} -> %{bv | name: n - i} end)
  end

  @doc """
  Returns `true` when two rigid bound-variable heads refer to the same
  binder slot in their respective terms (modulo independent renaming of
  the surrounding lambdas). The two terms are the sides of one pair, so
  they have the same number of binders.
  """
  @spec same_bound_slot?(Term.t(), Declaration.bound_var_t(), Term.t(), Declaration.bound_var_t()) ::
          boolean()
  def same_bound_slot?(left_term, left_head, right_term, right_head) do
    left_head.type == right_head.type and
      length(left_term.bvars) == length(right_term.bvars) and
      bound_slot(left_term, left_head) == bound_slot(right_term, right_head)
  end

  @doc """
  Computes the slot of a bound-variable head relative to a term's list of
  `:bvars`: the position of its binder counted from the outermost one. A
  head that refers to none of the term's own binders (a loose bound
  variable) gets a negative slot.

  A bound variable is identified by its de Bruijn index (`:name`), which
  counts the binders between the occurrence and its binder from the inside.
  The `:name` fields of the entries of `:bvars` are not consulted.
  """
  @spec bound_slot(Term.t(), Declaration.bound_var_t()) :: integer()
  def bound_slot(%Term{bvars: bvars}, %Declaration{kind: :bv, name: index}),
    do: length(bvars) - index
end
