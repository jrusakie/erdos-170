import Ruler170.Thirds

/-!
# An executable cross-check, outside the trusted proofs.
   Compare the complete output with checks/ReadPairs.expected. -/
open Ruler170.Regroup

private def pairs (a : ℚ) (depth : ℕ) : IO Unit := do
  for i in [0:depth+1] do
    let (n,k) := state (fun _ => a) i
    if depth < n then break
    IO.println s!"{depth} {i} {n} {k}"

open Ruler170.Balanced

private def symbol (x : Option ℤ) := match x with
  | none => "?"
  | some k => toString k

private def mask (a : ℚ) (depth : ℕ) : IO Unit := do
  let B := readAt (fun _ => a)
  for n in [0:depth+1] do
    let d := if n < depth then symbol (signed B n) else "."
    IO.println s!"individual {depth} {n} {symbol (B n)} {d}"

def main : IO Unit := do
  pairs shortQ 5
  pairs midQ 135
  pairs fineQ 327
  mask midQ 129
  mask fineQ 321
