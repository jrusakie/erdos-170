import Ruler170.ExactBlocks
import Ruler170.ExactDirect

/-!
Run the rational program and emit the entire jump list, including all
endpoint flags and all zero rows. The digest is independently computed by
checks/seed.py. This program is not imported by the proof.
-/
open Ruler170.Exact Ruler170.Exact.Short Ruler170.Exact.Elimination

private def coefficients : Poly → List ℚ
  | .nil => []
  | .cons a p => a :: coefficients p

private def fraction (q : ℚ) : String := s!"{q.num}/{q.den}"

private def showCell (n : ℕ) (k : Option ℤ) : IO Unit := do
  let s := match k with
    | none => "?"
    | some v => toString v
  IO.println s!"cell {n} {s}"

private def examples : IO Unit := do
  let f := segment 0 1 true (.scalar 1)
  let t := Curve.cross f f
  for x in [(-2:ℚ),-1,-1/2,0,1/3,1,2] do
    IO.println s!"tent {fraction x} {fraction (t.sample x)}"
  let M : Sq 3 := !![0, 1, 2; 2, 1, 3; 1, 0, 2]
  let X := inverse M
  for i in List.finRange 3 do
    for j in List.finRange 3 do
      IO.println s!"inverse {i.val} {j.val} {fraction (X i j)} {fraction ((X * M) i j)}"

def main : IO Unit := do
  examples
  let h := seed
  for j in h do
    let row := ((coefficients j.p).reverse.dropWhile (· == 0)).reverse
    IO.println s!"jump {fraction j.cut.x} {if j.cut.closed then 1 else 0} {row.length}"
    for x in row do IO.println s!"coeff {fraction x}"
  let s := start
  IO.println s!"normalized {fraction s}"
  IO.println s!"expanded {fraction (quick h)}"
  IO.println s!"value 140 {fraction (value 140)}"
  for i in [0:142] do
    let k := guardCell s shortError i
    if i ≤ 138 && k.isNone then throw (IO.userError "unexpected undecided cell")
    showCell i k
  for i in [0:138] do
    IO.println s!"term {i} {bit i} {fraction (term i)}"
  for i in [0:136] do
    let some k := Ruler170.Exact.Window.direct i |
      throw (IO.userError "missing old numerator")
    IO.println s!"old {i} {k}"
  for i in [0:91] do
    let n := Ruler170.Exact.Group.index value i
    if 140 < n+7 then throw (IO.userError "unexpected request past the fast range")
    let k := Ruler170.Exact.Group.num value (i+1)
    let m := Ruler170.Exact.Group.index value (i+1)
    let b := Ruler170.Exact.Group.block value i
    IO.println s!"block {i} {n} {m} {k} {fraction b}"
