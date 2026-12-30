module

public import Ruler170.TreeNine
import all Ruler170.ClusterSplit
public meta import Lean

/-!
# Local quantities used by the comparison

We take only the estimates used after localization. The auxiliary
elaborator replaces the record and its projections in a proof term.
The new declarations go through the ordinary Lean kernel individually.
In particular, there is no implication from Core to the full Data.
-/

@[expose] public section
open Real MeasureTheory Set

namespace Ruler170.Localization
open Windows Reduction Ruler170.Dual

structure Core (a b : ℝ) (μ : Measure ℝ) : Prop where
  low : 0.621922 ≤ initial μ
  high : initial μ ≤ 0.630288
  diff_lo : -0.0046781 ≤ initial μ - a
  diff_hi : initial μ - a ≤ 0.0036864
  var_le : variance μ ≤ 0.00001622
  gap_lo : 0 ≤ gap μ b
  gap_hi : gap μ b ≤ 0.004416
  total : initial μ + gap μ b ≤ 0.63281246
  excess : excessMass μ b ≤ 0.00059053
  later : (overflow μ b).real (Icc 0.20 1) / initial μ ≤ 0.00024125
  small : (cross μ).real (Ioo 0 0.02) / initial μ ≤ 5.70*variance μ

theorem Data.core {a b : ℝ} {μ : Measure ℝ} (d : Data a b μ) : Core a b μ :=
  ⟨d.low,d.high,d.diff_lo,d.diff_hi,d.var_le,d.gap_lo,d.gap_hi,d.total,d.excess,d.later,d.small⟩

end Ruler170.Localization

namespace Ruler170.Thin
open Lean
meta section

def rewriteCore (xs : NameSet) (e : Expr) : Expr :=
  e.replace fun
    | .const n us =>
      if (``Ruler170.Localization.Data).isPrefixOf n then
        some (.const (n.replacePrefix ``Ruler170.Localization.Data ``Ruler170.Localization.Core) us)
      else if xs.contains n then some (.const (n.appendAfter "_core") us)
      else none
    | _ => none

def transport (xs : NameSet) (n : Name) : CoreM Unit := do
  let info ← withoutExporting do getConstInfo n
  let ty := rewriteCore xs info.type
  let some proof := info.value? (allowOpaque := true)
    | throwError "body unavailable for {n}"
  let v := rewriteCore xs proof
  let name := n.appendAfter "_core"
  match info with
  | .thmInfo _ =>
    addDecl <| .thmDecl {name, levelParams := info.levelParams, type := ty, value := v}
  | .defnInfo d =>
    addDecl <| .defnDecl {
      name, levelParams := info.levelParams, type := ty, value := v
      hints := d.hints, safety := .safe }
  | _ => throwError "unsupported declaration {n}"

end

run_cmd Elab.Command.liftCoreM <| transport {} ``Ruler170.Borel.Setting.shift_cap

end Ruler170.Thin
#check @Ruler170.Localization.Core.mk
#check @Ruler170.Borel.Setting.shift_cap_core
#print axioms Ruler170.Localization.Data.core
#print axioms Ruler170.Borel.Setting.shift_cap_core
