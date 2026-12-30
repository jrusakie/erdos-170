module

public import Ruler170.LowGeometry
public import Ruler170.JetResult

/-!
# The local dual certificate from the two lower forms

The cluster and both pointwise estimates use the same signals and axes.
The zero-variance branch uses the actual atom in the tilting measure.
-/

@[expose] public section
open Real MeasureTheory Measure Set
noncomputable section

namespace Ruler170.Shares.Profiles
open Ruler170.Borel Ruler170.Spectral

variable {s : Setting} {k : Tilt} (p : Profiles k) (w : Corners s) (A : Axes)
    (d : Localization.Data s.a s.b s.μ)

theorem gap_excess (l : 0.62660077360 ≤ s.a) (h : hill w) (e : p.Even)
    (c : p.Checks w A) :
    let u := s.tests d k w
    let q := s.energy k
    let x := p.horizontal A s
    let y := p.vertical A s
    u.GapTest q s.fee (0.010*q + 0.5*x + 0.20*y) ∧
    u.ExcessTest q (0.00894*q + 0.3*x + 0.05*y) := by
  have E := s.power_eq d w p.match_H
  have a := from_gap _ _ _ (s.valid p.T) (p.gap_check w A d l h c)
  have b := from_excess _ _ _ (s.valid p.T) (p.excess_check w A d e c)
  unfold Share.joint at a b
  rw [E] at a b
  exact ⟨a,b⟩

theorem certificate_of_parts (hf : SparseRulers.Feasible s.μ)
    (l : 0.62660077360 ≤ s.a) (size : Stationary.size s.p ≤ 3)
    (h : hill w) (e : p.Even) (z : s.V = 0 → k.H = dirac 0) (c : p.Checks w A)
    (parts : (s.tests d k w).Parts (s.energy k) (p.horizontal A s) (p.vertical A s)) :
    Dual.Certificate s.a s.b s.h s.μ := by
  let u := s.tests d k w
  let x := p.horizontal A s
  let y := p.vertical A s
  have hx : 0 ≤ x := projection_pos A.u (s.components p.T)
  have hy : 0 ≤ y := projection_pos A.v (s.components p.T)
  have hn := s.norm_nonneg k
  obtain ⟨gb,eb⟩ := p.gap_excess w A d l h e c
  have decomp := u.decomposition
  rw [u.charge_eq hf] at decomp
  refine ⟨d.low,d.gap_hi,u.y.val,s.floor,s.fee,s.energy k,x,y,u.B,u.G,u.E,u.multiplier,
    s.regime d,hn,hx,decomp,u.cluster_bound d l hn parts,?_,?_,?_⟩
  · exact u.gap_payment d (by positivity) s.fee_nonneg gb
  · exact u.excess_payment d hn (by positivity) eb
  exact fun hv ↦ s.unsmoothed size (z hv)

end Ruler170.Shares.Profiles

namespace Ruler170.Wirtinger.Trace.Plan
open Ruler170.Borel Ruler170.Forms Ruler170.Shares

theorem low_certificate (P : Plan) (g : P.LowGeometry)
    {k : Tilt} (p : Profiles k) (s : Setting) (w : Corners s) (A : Axes)
    (hf : SparseRulers.Feasible s.μ) (d : Localization.Data s.a s.b s.μ)
    (ok : p.Admissible s.V) (h : hill w) (c : p.Checks w A)
    (e : ResidualTests s.b s.h s.p) (direct : (s.tests d k w).Direct (s.energy k))
    (fit : P.Precision (recipe s w A)) :
    Dual.Certificate s.a s.b s.h s.μ := by
  have T := Enclose.verified_residuals.narrow.toTables
  have l := (near_of_arc T.arc s).1
  have size : Stationary.size s.p ≤ 3 :=
    (T.variation_size s.sol.1 s.slope).trans (by norm_num)
  exact p.certificate_of_parts w A d hf l size h ok.1 ok.kernel.zero c
    (P.parts_of_low_geometry g T.arc p s w A d ok e direct fit)

end Ruler170.Wirtinger.Trace.Plan

#check @Ruler170.Shares.Profiles.gap_excess
#check @Ruler170.Shares.Profiles.certificate_of_parts
#check @Ruler170.Wirtinger.Trace.Plan.low_certificate
#print axioms Ruler170.Shares.Profiles.gap_excess
#print axioms Ruler170.Shares.Profiles.certificate_of_parts
#print axioms Ruler170.Wirtinger.Trace.Plan.low_certificate
