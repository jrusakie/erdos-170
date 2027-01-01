module

import Lean
public import Ruler170.FocusQuestion

/-!
Comparison with the isolated upstream object. This auxiliary module is never
imported by the proof. Only the names in the table are translated. The value
of the upstream placeholder and both upstream theorem proofs are ignored.
-/

open Lean Elab Command
open scoped Topology
@[expose] public section
namespace RouteSlot
open Ruler170.Question

def larger (N : ℕ) :=
  (Finset.range (N+2)).powerset.filter (PerfectRuler N)
def missing (N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ k ∈ Finset.range N, ∃ a₀ ∈ A, ∃ a₁ ∈ A, k = a₁ - a₀
def square : Prop :=
  Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 (erdos170.answer^2))
def even : Prop :=
  Filter.Tendsto (fun N : ℕ => F (2*N) / √(2*N:ℕ)) Filter.atTop (𝓝 erdos170.answer)
def hypothesis : Prop :=
  False → Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 erdos170.answer)

private def names : List (Name × Name) := [
  (`Erdos170.PerfectRuler,`Ruler170.Question.PerfectRuler),
  (`Erdos170.PerfectRulersLengthN,`Ruler170.Question.PerfectRulersLengthN),
  (`Erdos170.TrivialRuler,`Ruler170.Question.TrivialRuler),
  (`Erdos170.trivial_ruler_is_perfect,`Ruler170.Question.trivial_ruler_is_perfect),
  (`Erdos170.F._proof_1,`Ruler170.Question.F._proof_1),
  (`Erdos170.F,`Ruler170.Question.F),
  (`Erdos170.erdos170.answer,`Ruler170.Question.erdos170.answer),
  (`Erdos170.erdos170,`Ruler170.Question.erdos170)]

private def transfer (e : Expr) : Expr :=
  e.replace fun x => match x with
    | .const n us => (names.lookup n).map (fun m => .const m us)
    | _ => none

private def field (env : Environment) (n : Name) : CommandElabM ConstantInfo := do
  let some d := env.find? n | throwError "absent {n}"
  return d

private def body (d : ConstantInfo) : CommandElabM Expr := do
  let .defnInfo v := d | throwError "expected definition {d.name}"
  return v.value

private def inspect : CommandElabM Unit := do
  let env ← getEnv
  let some gold ← IO.getEnv "ROOT" | throwError "missing ROOT"
  let official := (gold : System.FilePath) / "work" / "sharp" / "route" / "statement" /
    "FormalConjectures" / "ErdosProblems" / "170.olean"
  let (data, _) ← readModuleData official
  for (n,m) in names do
    let some a := data.constants.find? (fun c => c.name == n) | throwError "absent original {n}"
    let b ← field env m
    unless a.levelParams.isEmpty && b.levelParams.isEmpty && transfer a.type == b.type do
      throwError "different type {m}"
    if n ∈ [`Erdos170.PerfectRuler,`Erdos170.PerfectRulersLengthN,
        `Erdos170.TrivialRuler,`Erdos170.F] then
      unless transfer (← body a) == (← body b) do throwError "different definition {m}"
      IO.println s!"SLOT VALUE {m}"
    IO.println s!"SLOT TYPE {m}"
  let answer ← body (← field env `Ruler170.Question.erdos170.answer)
  unless answer.isConstOf `Ruler170.Exact.Short.answer do throwError "wrong answer"
  let statement := (← field env `Ruler170.Question.erdos170).type
  unless statement.getUsedConstants.contains `Ruler170.Question.erdos170.answer &&
      statement.getUsedConstants.contains `Ruler170.Question.F do throwError "unused slot or sequence"
  for (n,expected) in [(`RouteSlot.larger,← body (← field env `Ruler170.Question.PerfectRulersLengthN)),
      (`RouteSlot.missing,← body (← field env `Ruler170.Question.PerfectRuler)),
      (`RouteSlot.square,statement),(`RouteSlot.even,statement),(`RouteSlot.hypothesis,statement)] do
    if (← body (← field env n)) == expected then throwError "accepted mutation {n}"
    IO.println s!"SLOT REJECT {n}"
  IO.println "SLOT PASS 8 4 5"

run_cmd inspect
end RouteSlot
