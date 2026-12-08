defmodule ShotUn.BoundSlotTest do
  use ExUnit.Case, async: false

  import ShotDs.Hol.Definitions
  import ShotDs.Hol.Dsl

  alias ShotDs.Data.Type
  alias ShotDs.Stt.TermFactory, as: TF

  # Rigid terms that differ only in which bound variable occurs below an inner
  # binder. After decomposition the binders of the outer and of the inner
  # abstraction are in one list, and the bound variables are told apart by
  # their de Bruijn index alone.

  defp g, do: TF.make_const_term("g", Type.new(:i, type_ii()))
  defp h, do: TF.make_const_term("h", Type.new(:i, type_iii()))

  describe "distinct bound variables below an inner binder" do
    test "pre-unification does not identify the two outer bound variables" do
      left =
        lambda([type_i(), type_i()], fn x, _y -> app(g(), lambda(type_i(), fn _z -> x end)) end)

      right =
        lambda([type_i(), type_i()], fn _x, y -> app(g(), lambda(type_i(), fn _z -> y end)) end)

      assert [] == Enum.to_list(ShotUn.unify({left, right}))
      assert [_solution] = Enum.to_list(ShotUn.unify({left, left}))
    end

    test "pre-unification does not identify an outer with an inner bound variable" do
      outer =
        lambda(type_i(), fn x -> app(h(), lambda([type_i(), type_i()], fn _y, _z -> x end)) end)

      first =
        lambda(type_i(), fn _x -> app(h(), lambda([type_i(), type_i()], fn y, _z -> y end)) end)

      second =
        lambda(type_i(), fn _x -> app(h(), lambda([type_i(), type_i()], fn _y, z -> z end)) end)

      assert [] == Enum.to_list(ShotUn.unify({outer, first}))
      assert [] == Enum.to_list(ShotUn.unify({outer, second}))
      assert [] == Enum.to_list(ShotUn.unify({first, second}))
    end

    test "matching and pattern unification tell them apart as well" do
      left =
        lambda([type_i(), type_i()], fn x, _y -> app(g(), lambda(type_i(), fn _z -> x end)) end)

      right =
        lambda([type_i(), type_i()], fn _x, y -> app(g(), lambda(type_i(), fn _z -> y end)) end)

      assert [] == Enum.to_list(ShotUn.match({left, right}))
      assert :error == ShotUn.pattern_unify({left, right})
    end
  end
end
