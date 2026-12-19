defmodule ShotUn.DeepeningTest do
  use ExUnit.Case, async: false

  import ShotDs.Hol.Definitions
  import ShotDs.Hol.Dsl

  alias ShotDs.Stt.TermFactory, as: TF
  alias ShotUn.UnifSolution

  defp a, do: TF.make_const_term("a", type_i())
  defp b, do: TF.make_const_term("b", type_i())
  defp f, do: TF.make_const_term("f", type_ii())

  # f applied n times
  defp tower(_f, 0, term), do: term
  defp tower(f, n, term), do: app(f, tower(f, n - 1, term))

  describe "unify_deepening/2" do
    test "finds a unifier beyond the default depth of unify/3" do
      x = TF.make_free_var_term("F", type_ii())
      problem = {app(x, a()), tower(f(), 14, a())}

      assert [] == Enum.to_list(ShotUn.unify(problem))

      assert {:complete, solutions} = ShotUn.unify_deepening(problem)
      # λx. f^14 a and λx. f^14 x
      assert length(solutions) == 2
      assert Enum.all?(solutions, &match?(%UnifSolution{flex_pairs: []}, &1))
    end

    test "says that a search without a solution is complete" do
      assert {:complete, []} == ShotUn.unify_deepening({a(), b()})
      assert {:complete, []} == ShotUn.unify_deepening({a(), b()}, first_depth: 0)
    end

    test "says when the largest bound gave up branches" do
      x = TF.make_free_var_term("F", type_ii())
      problem = {app(x, a()), tower(f(), 14, a())}

      assert {:depth_exceeded, []} == ShotUn.unify_deepening(problem, max_depth: 12)

      assert {:depth_exceeded, []} ==
               ShotUn.unify_deepening(problem, first_depth: 3, max_depth: 3)
    end

    test "stops as soon as the number of unifiers asked for is found" do
      # F (f a) = f (F a) has the unifiers λx. f^n x for every n.
      x = TF.make_free_var_term("F", type_ii())
      problem = {app(x, app(f(), a())), app(f(), app(x, a()))}

      assert {:limit_reached, [%UnifSolution{}]} = ShotUn.unify_deepening(problem, limit: 1)
      assert {:limit_reached, three} = ShotUn.unify_deepening(problem, limit: 3)
      assert length(three) == 3

      # One round at depth 2 finds its only unifier with its last branch; the
      # search must not go on to a larger bound for it.
      assert {:limit_reached, [%UnifSolution{}]} =
               ShotUn.unify_deepening(problem, first_depth: 2, limit: 1, max_depth: 1_000_000)
    end

    test "returns what it has when the time runs out" do
      x = TF.make_free_var_term("F", type_ii())
      problem = {app(x, app(f(), a())), app(f(), app(x, a()))}

      assert {:timed_out, solutions} = ShotUn.unify_deepening(problem, timeout: 100)
      assert solutions != []
    end

    test "returns at the time limit although single steps take long" do
      # The unifiers λx. f^n x of F (f a) = f (F a) grow, and so do the
      # steps of the search: before the search went on in a process of its
      # own, it returned up to 70 ms after a limit of 100 ms.
      x = TF.make_free_var_term("F", type_ii())
      problem = {app(x, app(f(), a())), app(f(), app(x, a()))}

      for timeout <- [50, 100, 300] do
        {micros, {:timed_out, solutions}} =
          :timer.tc(fn -> ShotUn.unify_deepening(problem, timeout: timeout) end)

        assert solutions != []
        assert div(micros, 1000) < timeout + 30
      end
    end

    test "a search that goes on in a process of its own finds what it finds in the calling process" do
      # Without a time limit the search stays in the calling process; with
      # one it moves to a process of its own after 10 ms. This one takes
      # longer than that.
      x = TF.make_free_var_term("F", type_ii())
      problem = {app(x, app(f(), a())), app(f(), app(x, a()))}

      {micros, {:limit_reached, here}} =
        :timer.tc(fn -> ShotUn.unify_deepening(problem, limit: 25) end)

      assert micros > 10_000

      assert {:limit_reached, there} = ShotUn.unify_deepening(problem, limit: 25, timeout: 60_000)
      assert Enum.map(there, &to_string/1) == Enum.map(here, &to_string/1)
      # The solutions are committed: they can be read in the calling process.
      assert Enum.all?(there, fn s -> Enum.all?(s.substitutions, &TF.get_term!(&1.term_id)) end)
    end

    test "a single round is the search of unify/3 with its status" do
      x = TF.make_free_var_term("X", type_iii())
      g = TF.make_const_term("g", type_iii())
      problem = {app(x, [a(), a()]), app(g, [a(), a()])}

      assert {:complete, solutions} =
               ShotUn.unify_deepening(problem, first_depth: 10, max_depth: 10)

      assert Enum.map(solutions, &to_string/1) ==
               problem |> ShotUn.unify(10) |> Enum.map(&to_string/1)
    end

    test "accepts a list of pairs and returns a trace under vis: true" do
      x = TF.make_free_var_term("X", type_i())

      assert {{:complete, [%UnifSolution{}]}, %ShotUn.Trace{root: root}} =
               ShotUn.unify_deepening([{x, a()}], vis: true)

      assert root.kind == :start
    end

    test "the bound grows by a factor of 2" do
      # λx. f^5 a takes six bindings: more than the first bound 6 allows
      # (a state at depth 0 yields no solution), so the second round finds it.
      x = TF.make_free_var_term("F", type_ii())
      problem = {app(x, a()), tower(f(), 5, a())}

      assert {{:complete, [_, _]}, %ShotUn.Trace{root: root}} =
               ShotUn.unify_deepening(problem, vis: true)

      assert root.depth == 12
    end

    test "a round that goes on from the states given up finds what a round started anew finds" do
      # Without vis: true a round continues the states the round before gave
      # up at its bound; with it, every round starts anew.
      x = TF.make_free_var_term("F", type_ii())
      y = TF.make_free_var_term("X", type_iii())
      g = TF.make_const_term("g", type_iii())

      problems = [
        {{app(x, app(f(), a())), app(f(), app(x, a()))}, [first_depth: 2, limit: 7]},
        {{app(x, a()), tower(f(), 9, a())}, [first_depth: 2]},
        {[{app(y, [a(), b()]), app(g, [tower(f(), 3, b()), a()])}], [first_depth: 1]}
      ]

      for {problem, opts} <- problems do
        {status, solutions} = ShotUn.unify_deepening(problem, opts)
        {{^status, anew}, _trace} = ShotUn.unify_deepening(problem, [vis: true] ++ opts)
        assert Enum.map(solutions, &to_string/1) == Enum.map(anew, &to_string/1)
        assert solutions != []
      end
    end

    test "rejects unknown options" do
      assert_raise ArgumentError, fn -> ShotUn.unify_deepening({a(), a()}, depth: 3) end
    end
  end
end
