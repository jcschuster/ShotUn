defmodule ShotUn.BinderNamesTest do
  use ExUnit.Case, async: false

  import ShotDs.Hol.Definitions
  import ShotDs.Hol.Dsl

  alias ShotDs.Data.Type
  alias ShotDs.Stt.TermFactory, as: TF
  alias ShotUn.Internal

  # The binders of a term are named by their de Bruijn index as seen from the
  # body, [n, ..., 2, 1] from the outermost one. Decomposition moves the
  # arguments of a rigid head below the binders of the pair, and the terms
  # it builds must keep this naming: `ShotDs` reads the names, e.g. in
  # `TF.primitive_term?/1`, which `ShotDs.Parser.unparse!/1` uses to print an
  # η-expanded variable as the bare variable.

  defp lam, do: TF.make_const_term("lam", Type.new(:i, type_ii()))
  defp l_var, do: TF.make_free_var_term("L", type_iii())
  defp h_var, do: TF.make_free_var_term("H", type_iii())

  defp names(id), do: Enum.map(TF.get_term!(id).bvars, & &1.name)

  # λx. lam (λy. L y y) =? λx. lam (λy. H x y): two decompositions leave the
  # flex-flex pair λx y. L y y =? λx y. H x y. Before the fix, the left side
  # was built with the binders named [1, 1] and was printed as `L`.
  test "a flex-flex pair below two binders keeps its arguments" do
    left =
      lambda(type_i(), fn _x -> app(lam(), lambda(type_i(), fn y -> app(l_var(), [y, y]) end)) end)

    right =
      lambda(type_i(), fn x -> app(lam(), lambda(type_i(), fn y -> app(h_var(), [x, y]) end)) end)

    expected_left = lambda([type_i(), type_i()], fn _x, y -> app(l_var(), [y, y]) end)

    for solutions <- [
          Enum.to_list(ShotUn.unify({left, right})),
          elem(ShotUn.unify_deepening([{left, right}], limit: 1), 1)
        ] do
      assert [%{substitutions: [], flex_pairs: [{l_id, r_id}]}] = solutions

      # The very terms λx y. L y y and H (η-expanded), shared with the ones
      # built directly.
      assert l_id == expected_left
      assert r_id == h_var()

      assert names(l_id) == [2, 1]
      assert {:ok, false} = TF.primitive_term?(l_id)
      assert ShotDs.Parser.unparse!(l_id) == "^[X1: $i, X2: $i]: (L @ X2 @ X2)"
    end
  end

  test "wrap_in_bvars names the binders by their de Bruijn index" do
    inner = lambda(type_i(), fn y -> app(l_var(), [y, y]) end)
    [outer_binder] = TF.get_term!(lambda(type_i(), fn x -> x end)).bvars

    wrapped =
      TF.with_scratchpad!(fn ->
        TF.commit_to_global!(Internal.wrap_in_bvars(inner, [outer_binder]))
      end)

    assert names(wrapped) == [2, 1]
    assert wrapped == lambda([type_i(), type_i()], fn _x, y -> app(l_var(), [y, y]) end)
  end
end
