defmodule ShotUn.MatchingFragmentTest do
  use ExUnit.Case, async: false

  alias ShotDs.Data.Term
  alias ShotDs.Stt.TermFactory, as: TF
  alias ShotUn.Fragment

  # The equations of the existential conjecture of a TPTP problem, with fresh variables for
  # its prefix.
  defp equations(source) do
    {:ok, problem} = ShotDs.Tptp.parse_tptp_string(source)
    {_name, conjecture} = problem.conjecture
    split(open(conjecture))
  end

  defp open(id) do
    case TF.get_term!(id) do
      %Term{bvars: [], head: %{kind: :co, name: "∃"}, args: [predicate]} ->
        [type | _] = TF.get_term!(predicate).type.args
        open(TF.fold_apply!(predicate, [TF.make_fresh_var_term(type)]))

      _ ->
        id
    end
  end

  defp split(id) do
    case TF.get_term!(id) do
      %Term{bvars: [], head: %{kind: :co, name: "∧"}, args: [l, r]} -> split(l) ++ split(r)
      %Term{bvars: [], head: %{kind: :co, name: "="}, args: [l, r]} -> [{l, r}]
    end
  end

  defp numeral(n),
    do:
      "(^[S: $i > $i, Z: $i]: " <>
        String.duplicate("(S @ ", n) <> "Z" <> String.duplicate(")", n) <> ")"

  @num "(($i > $i) > $i > $i)"

  # X * X = n over Church numerals: X (λw. X s w) z = sⁿ z.
  defp square(n) do
    equations("""
    thf(c, conjecture, ? [X: #{@num}] :
      ((^[S: $i > $i, Z: $i]: (X @ (^[W: $i]: (X @ S @ W)) @ Z)) = #{numeral(n)})).
    """)
  end

  # X * Y = 7 and X + Y = 5 has no solution over the naturals.
  defp no_solution do
    equations("""
    thf(c, conjecture, ? [X: #{@num}, Y: #{@num}] :
      (((^[S: $i > $i, Z: $i]: (X @ (^[W: $i]: (Y @ S @ W)) @ Z)) = #{numeral(7)})
      & ((^[S: $i > $i, Z: $i]: (X @ S @ (Y @ S @ Z))) = #{numeral(5)}))).
    """)
  end

  defp within(ms, fun) do
    task = Task.async(fun)
    Task.yield(task, ms) || (Task.shutdown(task, :brutal_kill) && :timeout)
  end

  test "a variable with an argument of function type is outside second-order matching" do
    refute Fragment.matching_problem?(square(4))
    refute Fragment.matching_problem?(no_solution())
  end

  test "a variable with arguments of base type only is inside it" do
    pairs =
      equations("""
      thf(f_type, type, f: $i > $i > $i).
      thf(a_type, type, a: $i).
      thf(c, conjecture, ? [X: $i > $i > $i] : ((X @ a @ a) = (f @ a @ a))).
      """)

    assert Fragment.matching_problem?(pairs)
  end

  test ":auto settles Church numeral problems that matching did not end on" do
    assert {:ok, [_]} =
             within(10_000, fn -> ShotUn.unify(square(4), 20, strategy: :auto) |> Enum.take(1) end)

    assert {:ok, []} =
             within(10_000, fn ->
               ShotUn.unify(no_solution(), 20, strategy: :auto) |> Enum.to_list()
             end)
  end
end
