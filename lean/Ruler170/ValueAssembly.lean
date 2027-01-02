module

public import Ruler170.ValueGeometry

/-! Comparación del valor sin el coste de clasificar los casos de igualdad. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open SparseRulers Reduction

/-- El término de exceso es suficiente incluso si se agotan todas las reservas. -/
theorem mass_of_nonneg {s : Setting} (hf : Feasible s.μ) (u : Smoothed s)
    (b : 0 ≤ u.B + u.G + u.E) : s.m ≤ s.μ.real (Icc 0 1) := by
  have hm : 0 < s.m := mass_pos s.sol.1.profile
  have hw : 0 ≤ s.μ.real (Icc 0 1) := measureReal_nonneg
  have hz : 0 ≤ s.z^2/(2*s.m) := by positivity
  have j := (add_nonneg b hz).trans (u.upper hf)
  have e := mul_nonneg j (show 0 ≤ 2*s.m by positivity)
  rw [add_mul,div_mul_cancel₀ _ (by positivity : 2*s.m ≠ 0),Setting.J] at e
  have h : 0 ≤ (s.μ.real (Icc 0 1) - s.m) * (s.μ.real (Icc 0 1) + s.m) := by
    linarith only [e]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h (add_pos_of_nonneg_of_pos hw hm))

/-- La reserva en el primer eje es libre. El coste del segundo se cancela. -/
theorem assembled {P : Plan} (g : P.LowGeometry)
    (s : Setting) (w : Corners s) (A : Axes) (hf : Feasible s.μ)
    (d : Localization.Core s.a s.b s.μ) (h : hill w) (r : ResidualTests s.b s.h s.p)
    (fit : P.Precision (Forms.recipe s w A)) {k : Tilt} {p : Profiles k} {price : ℝ}
    (even : p.Even) (c : LossCap p s.V price)
    (a : Windows (front s w) p A) (b : Bill (front s w) p price) :
    s.m ≤ s.μ.real (Icc 0 1) := by
  let u := s.tests_core d k w
  let x := p.horizontal A s
  let y := p.vertical A s
  have hx : 0 ≤ x := projection_pos A.u (s.components p.T)
  have hy : 0 ≤ y := projection_pos A.v (s.components p.T)
  have hn := s.norm_nonneg k
  have l := (near_of_arc Enclose.verified_residuals.narrow.toTables.arc s).1
  obtain ⟨gb,eb⟩ := p.gap_excess_core w A d l h even a.transfer
  have G := u.gap_payment_core d (by positivity) s.fee_nonneg gb
  have E := u.excess_payment_core d hn (by positivity) eb
  have hm : ((Dual.cross s.μ).restrict (Ioo 0 s.b)).real univ = initial s.μ * Reduction.gap s.μ s.b := by
    rw [measureReal_restrict_apply_univ,Dual.gap_eq,mul_div_cancel₀ _ s.small.ne']
  have gap' := Translation.gap s.small hm d.gap_hi G
  have ex := Translation.excess s.small E
  have quad := quadratic_price g s w A d even c r fit
  have main := b.covers d
  apply mass_of_nonneg hf u
  rw [u.cluster_sum]
  change -5.70*s.fee*s.V ≤ u.G + s.γ*s.energy k +
    (0.010*s.energy k + 0.5*x + 0.20*y) at gap'
  change 0 ≤ u.E + 0.00107*s.energy k + (0.00894*s.energy k + 0.3*x + 0.05*y) at ex
  change 0.041018*s.energy k + x + 0.25*y - price ≤ u.quadratic at quad
  linarith only [main,quad,gap',ex,hx]

end Ruler170.Affine
open Ruler170.Affine
#check @mass_of_nonneg
#check @assembled
#print axioms mass_of_nonneg
#print axioms assembled
