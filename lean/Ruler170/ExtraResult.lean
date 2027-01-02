module

public import Ruler170.ExtraClose
import all Ruler170.DriftTransport

/-! Comparación con el nuevo reparto de energía y las cargas central y de fuerza certificadas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Extra

open Reduction

def Program : Prop :=
  ∀ v ∈ Ioc (0:ℝ) 0.00001622, ∃ (k : Tilt) (p : Profiles k),
    p.Even ∧ Gap.Scaled k v ∧ LossCap p v (Price.leakage v) ∧ Fixed p ∧
    ∀ u, Domain (exactSource chosen exactPair.2) u → Extended u → u.V = v →
      (Edges fun a ↦ LawBound (atBeta u a) p) ∧
      Shares.power (contours p u.b u.loL u.hiL) ≤ (Price.ell v)^2 ∧
      Price.minimum v u.β ≤ u.available k

theorem exclude (s : Setting) (w : Corners s) (A : Axes) (g : Marked s.m s.μ)
    (d : LocalBounds s.a s.b s.μ) (h : hill w) (r : ResidualTests s.b s.h s.p)
    (cmp : Energy.Uniform (Forms.recipe s w A)) {k : Tilt} {p : Profiles k} {price : ℝ}
    (even : p.Even) (c : LossCap p s.V price)
    (pay : Payment (front s w) p A)
    (high : ∀ t ∈ Icc s.b 1, Admissible (front s w) p A t)
    (b : Paid (front s w) p price) : False := by
  let u := s.tests_core_five d k w
  let x := p.horizontal A s
  let y := p.vertical A s
  have gap' := pay_gap d w h p A pay
  have ex := enough g d w p even A high
  unfold Share.joint at gap' ex
  rw [s.power_eq_core_five d w p.match_H] at gap' ex
  have quad := Energy.quadratic_five s w A d even c r cmp
  have main := covers d b
  apply (Marked.negative g u).not_ge
  rw [u.cluster_sum]
  change -5.70*s.fee*s.V ≤ u.G + s.γ*s.energy k +
    (0.010*s.energy k + 0.5*x + 0.20*y) at gap'
  change 0 ≤ u.E + (0.012*s.energy k + 0.5*x + 0.05*y) at ex
  change 0.041018*s.energy k + x + 0.25*y - price ≤ u.quadratic at quad
  have γ : s.γ ≤ 0.004416 := d.gap_hi
  linarith only [main,quad,gap',ex,mul_le_mul_of_nonneg_right γ (s.norm_nonneg k)]

theorem exclusion (f : Program) : Exclusion := by
  intro s g d hv
  obtain ⟨k,p,even,K,hc,fp,h⟩ := f s.V ⟨hv,d.var_le⟩
  have M := chosen_model chosen s.a s.b s.h s.w s.p s.sol s.slope
  let w := M.corners s
  have D : Domain (exactSource chosen exactPair.2) (front s w) :=
    domain_of_corners_core_five s w rfl rfl d
  obtain ⟨E,L,B⟩ := h _ D (extended D) rfl
  obtain ⟨low,close⟩ := fixed_prices D fp E
  have R := Gap.rates D p even K d.var_le
  have n := (near_of_arc Enclose.verified_residuals.narrow.toTables.arc s).2
  apply exclude s w chosen g d M.order M.residual _ even hc
    (R.pay low D.gap.1) (all_prices D even K.light close)
    (receipt D ⟨hv,d.var_le⟩ even K.light L B)
  exact fun _ a o r hr ↦ Joint.signal_bound (Forms.regular s w chosen) n M.fit hr
    (IntegerAxes.signs r hr) (Panels.chosen_bounds r hr) a o

end Extra

end Spill
end Ruler170.Affine

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.Wirtinger.Trace.IntegerAxes
open Ruler170.Localization.Drift Ruler170.Affine.Spill

theorem erdos170.extra_lower (l : AtFive Short.answer) (f : Extra.Program) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) :=
  erdos170.five_lower l (Extra.exclusion f)

theorem erdos170.extra_value (l : AtFive Short.answer) (f : Extra.Program) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.five_value l (Extra.exclusion f)

end Erdos170
open Erdos170 Ruler170.Affine.Spill
#print Extra.Program
#check @Extra.exclude
#print axioms Extra.exclude
#check @Extra.exclusion
#check @erdos170.extra_lower
#check @erdos170.extra_value
#print axioms Extra.exclusion
#print axioms erdos170.extra_lower
#print axioms erdos170.extra_value
