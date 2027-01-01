module

public import Ruler170.DriftFive
import all Ruler170.TreeCore
import all Ruler170.TreeCoreLine
import all Ruler170.JointResult
import all Ruler170.AffineBill
import all Ruler170.ValueGeometry
public meta import Lean

/-! Repetición en el núcleo de los términos que no requieren las dos cotas de exceso.
    El orden de los nombres se calcula sólo a partir de las dependencias de las pruebas. -/

@[expose] public section
namespace Ruler170.Localization.Drift.Recheck
open Lean
meta section

def replaceBounds (xs : NameSet) (e : Expr) : Expr :=
  e.replace fun
    | .const n us =>
      if (``Ruler170.Localization.Core).isPrefixOf n then
        some (.const (n.replacePrefix ``Ruler170.Localization.Core ``Ruler170.Localization.Drift.LocalBounds) us)
      else if xs.contains n then some (.const (n.appendAfter "_five") us)
      else none
    | _ => none

def transport (xs : NameSet) (n : Name) : CoreM Unit := do
  let info ← withoutExporting do getConstInfo n
  let ty := replaceBounds xs info.type
  let some proof := info.value? (allowOpaque := true)
    | throwError "body unavailable for {n}"
  let v := replaceBounds xs proof
  let name := n.appendAfter "_five"
  match info with
  | .thmInfo _ =>
    addDecl <| .thmDecl {name, levelParams := info.levelParams, type := ty, value := v}
  | .defnInfo d =>
    addDecl <| .defnDecl {
      name, levelParams := info.levelParams, type := ty, value := v
      hints := d.hints, safety := .safe }
  | _ => throwError "unsupported declaration {n}"

def recheck : Nat → Name → NameSet → CoreM NameSet
  | 0, n, _ => throwError "dependency depth exceeded at {n}"
  | depth+1, n, seen => do
    if seen.contains n then return seen
    if (← getEnv).contains (n.appendAfter "_five") then return seen.insert n
    let info ← withoutExporting do getConstInfo n
    let some v := info.value? (allowOpaque := true)
      | throwError "missing local proof {n}"
    let mut xs := seen
    for m in v.getUsedConstants do
      if (``Ruler170.Localization.Core).isPrefixOf m then continue
      if xs.contains m then continue
      let k ← withoutExporting do getConstInfo m
      if k.type.containsConst (· == ``Ruler170.Localization.Core) then
        xs ← recheck depth m xs
    transport xs n
    logInfo m!"Five {n}"
    return xs.insert n

end

run_cmd Elab.Command.liftCoreM do
  let mut seen := ({} : NameSet)
  for n in [``Ruler170.Affine.Energy.quadratic,
      ``Ruler170.Affine.Bill.covers,
      ``Ruler170.Affine.domain_of_corners_core,
      ``Ruler170.Borel.Setting.power_eq_core,
      ``Ruler170.Borel.Smoothed.gap_payment_core,
      ``Ruler170.Shares.Profiles.gap_core,
      ``Ruler170.Shares.mixed_mass_core,
      ``Ruler170.Shares.Profiles.excess_linear_core,
      ``Ruler170.Shares.Profiles.early_core] do
    seen ← recheck 80 n seen

end Ruler170.Localization.Drift.Recheck

#check @Ruler170.Affine.Energy.quadratic_five
#check @Ruler170.Affine.Bill.covers_five
#check @Ruler170.Affine.domain_of_corners_core_five
#check @Ruler170.Borel.Setting.power_eq_core_five
#check @Ruler170.Borel.Smoothed.gap_payment_core_five
#check @Ruler170.Shares.Profiles.gap_core_five
#check @Ruler170.Shares.mixed_mass_core_five
#check @Ruler170.Shares.Profiles.excess_linear_core_five
#check @Ruler170.Shares.Profiles.early_core_five
#print axioms Ruler170.Affine.Energy.quadratic_five
#print axioms Ruler170.Affine.Bill.covers_five
#print axioms Ruler170.Affine.domain_of_corners_core_five
#print axioms Ruler170.Borel.Setting.power_eq_core_five
#print axioms Ruler170.Borel.Smoothed.gap_payment_core_five
#print axioms Ruler170.Shares.Profiles.gap_core_five
#print axioms Ruler170.Shares.mixed_mass_core_five
#print axioms Ruler170.Shares.Profiles.excess_linear_core_five
#print axioms Ruler170.Shares.Profiles.early_core_five
