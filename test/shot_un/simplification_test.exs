defmodule ShotUn.SimplificationTest do
  use ExUnit.Case, async: false

  import ShotDs.Hol.Definitions
  import ShotDs.Hol.Dsl

  alias ShotDs.Data.Type
  alias ShotDs.Stt.Semantics
  alias ShotDs.Stt.TermFactory, as: TF
  alias ShotUn.UnifSolution

  # What pre-unification decides without search. "Decides" is observed with
  # `unify_deepening/2`: `{:complete, []}` says that the search ended without
  # giving up a branch at the depth bound; the timeout only keeps a failing
  # test short.

  @timeout 3_000

  defp a, do: TF.make_const_term("a", type_i())
  defp b, do: TF.make_const_term("b", type_i())
  defp f, do: TF.make_const_term("f", type_ii())
  defp g, do: TF.make_const_term("g", type_iii())

  defp tower(_f, 0, term), do: term
  defp tower(f, n, term), do: app(f, tower(f, n - 1, term))

  defp decide(pairs), do: ShotUn.unify_deepening(pairs, timeout: @timeout, limit: 20)

  # Every solution without flex-flex pairs makes the two sides of every pair equal.
  defp assert_unifiers(pairs, solutions) do
    for %UnifSolution{substitutions: substs, flex_pairs: []} <- solutions, {l, r} <- pairs do
      assert Semantics.subst!(substs, l) == Semantics.subst!(substs, r)
    end
  end

  describe "search order" do
    test "a clash is found before the search branches on an earlier flex-rigid pair" do
      # F (f a) = f (F a) has infinitely many unifiers; a = b has none.
      x = TF.make_free_var_term("F", type_ii())
      loop = {app(x, app(f(), a())), app(f(), app(x, a()))}

      assert {:complete, []} == decide([loop, {a(), b()}])
      assert [] == Enum.to_list(ShotUn.unify([loop, {a(), b()}], 50))
    end

    test "a binding is made before the search branches on an earlier flex-rigid pair" do
      x = TF.make_free_var_term("F", type_ii())
      y = TF.make_free_var_term("Y", type_i())
      pairs = [{app(x, y), app(f(), a())}, {y, b()}]

      assert {:complete, solutions} = decide(pairs)
      # λz. f a only: Y is b before F is chosen, so no projection survives.
      assert length(solutions) == 1
      assert_unifiers(pairs, solutions)
    end

    test "a postponed pair that a binding made rigid is simplified first" do
      x = TF.make_free_var_term("X", type_i())
      y = TF.make_free_var_term("Y", type_i())
      z = TF.make_free_var_term("F", type_ii())
      loop = {app(z, app(f(), a())), app(f(), app(z, a()))}

      # X = Y is flex-flex until X is a and Y is b.
      assert {:complete, []} == decide([{x, y}, loop, {x, a()}, {y, b()}])
    end

    test "the unifiers of a single flex-rigid pair come in the order of unify/3 before" do
      x = TF.make_free_var_term("X", type_iii())
      solutions = Enum.to_list(ShotUn.unify({app(x, [a(), b()]), app(g(), [a(), b()])}))

      terms =
        for %UnifSolution{substitutions: [%{term_id: id}], flex_pairs: []} <- solutions, do: id

      # imitation before projection, and the first argument of g before the second
      assert terms == [
               lambda([type_i(), type_i()], fn _x, _y -> app(g(), [a(), b()]) end),
               lambda([type_i(), type_i()], fn _x, y -> app(g(), [a(), y]) end),
               lambda([type_i(), type_i()], fn x, _y -> app(g(), [x, b()]) end),
               lambda([type_i(), type_i()], fn x, y -> app(g(), [x, y]) end)
             ]
    end

    test "a state at depth 0 fails on a clash instead of being given up" do
      x = TF.make_free_var_term("F", type_ii())
      pairs = [{app(x, a()), b()}, {app(x, b()), a()}]

      # After the one binding allowed, b = a or a = b is a clash.
      assert {:complete, []} == ShotUn.unify_deepening(pairs, first_depth: 1, max_depth: 1)
    end
  end

  describe "occurs check" do
    test "X = f X fails without search" do
      x = TF.make_free_var_term("X", type_i())
      assert {:complete, []} == decide({x, app(f(), x)})
      assert {:complete, []} == decide({app(g(), [a(), app(f(), x)]), x})
    end

    test "X = c X fails without search for a variable of function type" do
      x = TF.make_free_var_term("X", type_ii())
      c = TF.make_const_term("c", Type.new(:i, [type_ii(), type_i()]))

      # λy. X y = λy. c (λz. X z) y
      assert {:complete, []} == decide({x, lambda(type_i(), fn y -> app(c, [x, y]) end)})
    end

    test "an occurrence below another variable does not fail: X = f (F X)" do
      x = TF.make_free_var_term("X", type_i())
      z = TF.make_free_var_term("F", type_ii())
      pair = {x, app(f(), app(z, x))}

      # F may discard its argument: F = λz. a, X = f a.
      assert [_ | _] = Enum.to_list(ShotUn.unify(pair))
      assert {_status, [_ | _]} = decide(pair)

      assert {:complete, solutions} = decide([pair, {app(z, b()), a()}])
      assert_unifiers([pair, {app(z, b()), a()}], solutions)

      assert Enum.any?(solutions, fn %UnifSolution{substitutions: substs} ->
               Enum.any?(substs, &(&1.fvar.name == "X" and &1.term_id == app(f(), a())))
             end)
    end

    test "an applied occurrence does not fail: X = λy. y (X (λz. a))" do
      x = TF.make_free_var_term("X", Type.new(:i, type_ii()))
      right = lambda(type_ii(), fn y -> app(y, app(x, lambda(type_i(), fn _z -> a() end))) end)

      assert {_status, solutions} = decide({x, right})
      assert_unifiers([{x, right}], solutions)

      # λy. y a
      assert Enum.any?(solutions, fn %UnifSolution{substitutions: [%{term_id: id}]} ->
               id == lambda(type_ii(), fn y -> app(y, a()) end)
             end)
    end

    test "X = F X stays a flex-flex pair" do
      x = TF.make_free_var_term("X", type_i())
      z = TF.make_free_var_term("F", type_ii())
      pair = {x, app(z, x)}

      # Solvable, e.g. by F = λz. z.
      assert {:complete, [%UnifSolution{substitutions: [], flex_pairs: [^pair]}]} = decide(pair)
    end

    test "F (f a) = f (F a) keeps its unifiers" do
      x = TF.make_free_var_term("F", type_ii())
      pair = {app(x, app(f(), a())), app(f(), app(x, a()))}

      assert {:limit_reached, solutions} = ShotUn.unify_deepening(pair, limit: 4)
      assert_unifiers([pair], solutions)
    end
  end

  describe "bindings without search" do
    test "a variable of function type is bound to a term it does not occur in" do
      x = TF.make_free_var_term("F", type_ii())
      deep = lambda(type_i(), fn y -> tower(f(), 14, y) end)

      # Imitation step by step would need 15 bindings.
      assert [%UnifSolution{substitutions: [%{term_id: ^deep}], flex_pairs: []}] =
               Enum.to_list(ShotUn.unify({x, deep}))

      assert [%UnifSolution{substitutions: [%{term_id: ^deep}], flex_pairs: []}] =
               Enum.to_list(ShotUn.unify({deep, x}, 1))
    end

    test "λx. X = λx. t is X = t when t does not depend on x" do
      x = TF.make_free_var_term("X", type_i())
      deep = tower(f(), 14, a())
      pair = {lambda(type_i(), fn _ -> x end), lambda(type_i(), fn _ -> deep end)}

      assert [%UnifSolution{substitutions: [%{term_id: ^deep}], flex_pairs: []}] =
               Enum.to_list(ShotUn.unify(pair, 1))
    end

    test "λx y. F y = λx y. t is F = λy. t when t does not depend on x" do
      x = TF.make_free_var_term("F", type_ii())
      body = fn y -> app(g(), [y, tower(f(), 12, y)]) end
      left = lambda([type_i(), type_i()], fn _x, y -> app(x, y) end)
      right = lambda([type_i(), type_i()], fn _x, y -> body.(y) end)
      expected = lambda(type_i(), body)

      assert [%UnifSolution{substitutions: [%{term_id: ^expected}], flex_pairs: []}] =
               Enum.to_list(ShotUn.unify({left, right}, 1))
    end

    test "λx. X = λx. t fails when t keeps x" do
      x = TF.make_free_var_term("X", type_i())
      pair = {lambda(type_i(), fn _ -> x end), lambda(type_i(), fn y -> app(f(), y) end)}

      assert {:complete, []} == ShotUn.unify_deepening(pair, first_depth: 1, max_depth: 1)
    end

    test "λx. X = λx. f (F x) is left to the general rules" do
      x = TF.make_free_var_term("X", type_i())
      z = TF.make_free_var_term("F", type_ii())
      pair = {lambda(type_i(), fn _ -> x end), lambda(type_i(), fn y -> app(f(), app(z, y)) end)}

      # F may discard x: a pre-unifier binds X to f H and leaves λx. H = λx. F x.
      assert {:complete, [%UnifSolution{flex_pairs: [_]}]} = decide(pair)
    end

    test "a binding is completed by the bindings made after it" do
      # X is bound to f Y first, Y to g a a afterwards: the solution binds
      # X to f (g a a), and the trace shows the bindings in that form too.
      x = TF.make_free_var_term("X", type_i())
      y = TF.make_free_var_term("Y", type_i())
      gaa = app(g(), [a(), a()])
      fgaa = app(f(), gaa)
      pairs = [{x, app(f(), y)}, {y, gaa}]

      assert [%UnifSolution{substitutions: substs, flex_pairs: []}] =
               Enum.to_list(ShotUn.unify(pairs))

      assert Enum.sort(Enum.map(substs, &{&1.fvar.name, &1.term_id})) ==
               [{"X", fgaa}, {"Y", gaa}]

      assert {{:complete, [_]}, trace} = ShotUn.unify_deepening(pairs, vis: true)
      assert [%{substs: shown}] = solution_nodes(trace.root)
      assert Enum.find(shown, &String.starts_with?(&1, "[X")) =~ "g"
    end

    defp solution_nodes(%{kind: :solution} = node), do: [node]
    defp solution_nodes(%{children: children}), do: Enum.flat_map(children, &solution_nodes/1)

    test "flex-flex pairs are still deferred, not bound" do
      x = TF.make_free_var_term("X", type_i())
      y = TF.make_free_var_term("Y", type_i())

      assert [%UnifSolution{substitutions: [], flex_pairs: [{^x, ^y}]}] =
               Enum.to_list(ShotUn.unify({x, y}))
    end
  end

  describe "projections" do
    test "a projection onto an argument with another rigid head is not tried" do
      # F a (G b) = g a a: the projection onto a gives a = g a a, a clash
      # one step later; only the imitation and the projection onto G b are
      # tried at the top.
      x = TF.make_free_var_term("F", type_iii())
      y = TF.make_free_var_term("G", type_ii())
      pair = {app(x, [a(), app(y, b())]), app(g(), [a(), a()])}

      ShotUn.Tracer.start()

      try do
        assert {:complete, solutions} = decide(pair)
        assert_unifiers([pair], solutions)
        tree = ShotUn.Tracer.collect(:pre_unification)
        assert [deferred] = tree.root.children
        assert length(deferred.children) == 2
      after
        ShotUn.Tracer.stop()
      end
    end

    test "a projection onto an argument whose head is the rigid head is tried" do
      # λh. F (h a) = λh. h a: F = λz. z, by a projection onto h a.
      x = TF.make_free_var_term("F", type_ii())
      left = lambda(type_ii(), fn h -> app(x, app(h, a())) end)
      right = lambda(type_ii(), fn h -> app(h, a()) end)

      assert {:complete, [_] = solutions} = decide({left, right})
      assert_unifiers([{left, right}], solutions)
    end
  end

  describe "bound variables of the rigid side" do
    test "a flex-rigid pair fails when the rigid side keeps a bound variable the flex side cannot have" do
      x = TF.make_free_var_term("F", type_ii())

      # λx. F a = λx. g (F a) x: without the check, imitation goes on for ever.
      left = lambda(type_i(), fn _x -> app(x, a()) end)
      right = lambda(type_i(), fn y -> app(g(), [app(x, a()), y]) end)

      assert {:complete, []} == decide({left, right})
      assert {:complete, []} == decide({right, left})
    end

    test "the bound variable may be deep in the rigid side" do
      x = TF.make_free_var_term("F", type_ii())
      left = lambda(type_i(), fn _x -> app(x, a()) end)
      right = lambda(type_i(), fn y -> tower(f(), 14, y) end)

      # Imitation would have to go down the whole tower to find out.
      assert {:complete, []} ==
               ShotUn.unify_deepening({left, right}, first_depth: 3, max_depth: 3)
    end

    test "the bound variable may be the rigid head itself" do
      x = TF.make_free_var_term("F", type_ii())
      left = lambda(type_ii(), fn _y -> app(x, a()) end)
      right = lambda(type_ii(), fn y -> app(y, app(x, a())) end)

      assert {:complete, []} == decide({left, right})
    end

    test "an occurrence below a variable of the flex side counts" do
      x = TF.make_free_var_term("F", type_ii())
      y = TF.make_free_var_term("G", type_ii())
      left = lambda(type_i(), fn z -> app(x, app(y, z)) end)
      right = lambda(type_i(), fn z -> app(f(), z) end)

      assert {:complete, solutions} = decide({left, right})
      assert solutions != []
      assert_unifiers([{left, right}], solutions)
    end

    test "an occurrence below a variable of the rigid side does not fail" do
      x = TF.make_free_var_term("F", type_ii())
      y = TF.make_free_var_term("G", type_ii())
      left = lambda(type_i(), fn _z -> app(x, a()) end)
      right = lambda(type_i(), fn z -> app(f(), app(y, z)) end)

      # G = λz. a, F = λz. f z among others
      assert {_status, [_ | _]} = decide({left, right})
    end

    test "an argument discarded by an earlier binding offers nothing" do
      # Y = λs z. z, then λs z. X (Y s) z = λs z. f s: X (λw. w) z cannot have s.
      x = TF.make_free_var_term("X", Type.new(:i, [type_ii(), type_i()]))
      y = TF.make_free_var_term("Y", type_iii())
      second = lambda([type_i(), type_i()], fn _s, z -> z end)
      left = lambda([type_i(), type_i()], fn s, z -> app(x, [app(y, s), z]) end)
      right = lambda([type_i(), type_i()], fn s, _z -> app(f(), s) end)

      assert {:complete, []} == decide([{left, right}, {y, second}])

      # Without that binding there are unifiers.
      assert {_status, [_ | _]} = decide({left, right})
    end

    test "inner binders of the rigid side are not confused with outer ones" do
      x = TF.make_free_var_term("F", type_ii())
      h = TF.make_const_term("h", Type.new(:i, type_ii()))
      left = lambda(type_i(), fn _x -> app(x, a()) end)
      right = lambda(type_i(), fn _x -> app(h, lambda(type_i(), fn z -> z end)) end)

      assert {:complete, solutions} = decide({left, right})
      assert length(solutions) == 1
      assert_unifiers([{left, right}], solutions)
    end
  end
end
