module

public import Ruler170.TreeCore
import all Ruler170.LowCertificate
import all Ruler170.LowGeometry
import all Ruler170.LowProgram
import all Ruler170.LowProjection
import all Ruler170.ShareBudget
import all Ruler170.ShareConclusion
import all Ruler170.ShareData
import all Ruler170.ShareGapMass
import all Ruler170.ShareJumps
import all Ruler170.ShareLag
import all Ruler170.ShareOverflow
import all Ruler170.ShareQuadratic
import all Ruler170.ShareShape
import all Ruler170.ShareSuprema
import all Ruler170.ShareTests
import all Ruler170.ShareWidth
import all Ruler170.AffineCertificate
import all Ruler170.AffineDirect
import all Ruler170.AffineEnergy
import all Ruler170.AffineExpansion
import all Ruler170.AffineFixed
import all Ruler170.AffineRead
import all Ruler170.Energy
import all Ruler170.ClusterSplit
import all Ruler170.Envelope
import all Ruler170.PointCosts
import all Ruler170.FrequencyForm
import all Ruler170.TwoVertices
import all Ruler170.ChargeEstimate
import all Ruler170.OperatorTests
import all Ruler170.FormCore
import all Ruler170.FormRecipe

/-!
# Recheck the local comparison using the smaller localization record

Only dependencies having a binder of type Localization.Data are
transported. A missing field or an unchanged proof requiring the old
binder gives a kernel type error. The public theorem at the end checks
the entire interface, including the order of its quantifiers.
-/

@[expose] public section
open Real MeasureTheory Set

namespace Ruler170.Thin
open Lean
meta section

def recheck : Nat → Name → NameSet → CoreM NameSet
  | 0, n, _ => throwError "dependency depth exceeded at {n}"
  | depth+1, n, seen => do
    if seen.contains n then return seen
    if (← getEnv).contains (n.appendAfter "_core") then return seen.insert n
    let info ← withoutExporting do getConstInfo n
    let some v := info.value? (allowOpaque := true)
      | throwError "missing local proof {n}"
    let mut xs := seen
    for m in v.getUsedConstants do
      if (``Ruler170.Localization.Data).isPrefixOf m then continue
      if xs.contains m then continue
      let k ← withoutExporting do getConstInfo m
      if k.type.containsConst (· == ``Ruler170.Localization.Data) then
        xs ← recheck depth m xs
    transport xs n
    logInfo m!"Core: {n}"
    return xs.insert n

end

run_cmd Elab.Command.liftCoreM do
  discard <| recheck 80 ``Ruler170.Affine.Line.low_certificate {}

end Ruler170.Thin

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Shares Ruler170.Wirtinger.Trace

theorem Line.core_certificate {B : Source} (g : B.plan.LowGeometry) (m : B.FixedModel)
    {k : Tilt} {p : Profiles k} {v : ℝ} (l : Line B p v) (a : p.Admissible v)
    (s : Setting) (hv : s.V = v) (hf : SparseRulers.Feasible s.μ)
    (d : Localization.Core s.a s.b s.μ) : Dual.Certificate s.a s.b s.h s.μ :=
  Line.low_certificate_core g m l a s hv hf d

end Ruler170.Affine
#check @Ruler170.Affine.Line.core_certificate
#print axioms Ruler170.Affine.Line.core_certificate
