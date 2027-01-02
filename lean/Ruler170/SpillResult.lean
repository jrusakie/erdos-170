module

public import Ruler170.SpillPrice
import all Ruler170.DriftTransport

/-! Comparación con cinco cotas del frente y pago puntual del exceso. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open Reduction IntegerAxes

structure Checks (u : Front) {k : Tilt} (p : Profiles k) (A : Axes) : Prop where
  envelope : ∀ t ∈ Ioo (0:ℝ) u.b, Translation.Enclosure (fee u.V) t (u.gapValue k t)
  low : ∀ t ∈ Ioo (0:ℝ) u.b,
    Shares.gap.price A (contours p u.b (u.first t) (u.second t)) ≤ Translation.price t
  high : ∀ t ∈ Icc u.b 1, Point u p A t

/-- El filtro y la fuga son comunes a todos los frentes de igual varianza. -/
def Families (A : Axes) : Prop :=
  ∀ v ∈ Ioc (0:ℝ) 0.00001622, ∃ (k : Tilt) (p : Profiles k) (price : ℝ),
    p.Even ∧ LossCap p v price ∧
    ∀ u, Domain (exactSource A exactPair.2) u → Extended u → u.V = v →
      Checks u p A ∧ Bill u p price

theorem exclude (s : Setting) (w : Corners s) (A : Axes) (g : Marked s.m s.μ)
    (d : LocalBounds s.a s.b s.μ) (h : hill w) (r : ResidualTests s.b s.h s.p)
    (cmp : Energy.Uniform (Forms.recipe s w A)) {k : Tilt} {p : Profiles k} {price : ℝ}
    (even : p.Even) (c : LossCap p s.V price)
    (a : Checks (front s w) p A) (b : Bill (front s w) p price) : False := by
  let u := s.tests_core_five d k w
  let x := p.horizontal A s
  let y := p.vertical A s
  have hx : 0 ≤ x := projection_pos A.u (s.components p.T)
  have hy : 0 ≤ y := projection_pos A.v (s.components p.T)
  have hn := s.norm_nonneg k
  have l := (near_of_arc Enclose.verified_residuals.narrow.toTables.arc s).1
  have F : (p.gapFamily w).InGap u A (s.components p.T) s.fee :=
    ⟨a.envelope,fun _ _ ↦ p.valid _ _ _,a.low,fun t z ↦ p.gap_core_five w d t l h z⟩
  have gb := from_gap _ _ _ (s.valid p.T) F
  have ex := sufficient g d w p even A a.high
  unfold Share.joint at gb ex
  rw [s.power_eq_core_five d w p.match_H] at gb ex
  change u.GapTest (s.energy k) s.fee (0.010*s.energy k + 0.5*x + 0.20*y) at gb
  have G := u.gap_payment_core_five d (by positivity) s.fee_nonneg gb
  have hm : ((Dual.cross s.μ).restrict (Ioo 0 s.b)).real univ = initial s.μ * Reduction.gap s.μ s.b := by
    rw [measureReal_restrict_apply_univ,Dual.gap_eq,mul_div_cancel₀ _ s.small.ne']
  have gap' := Translation.gap s.small hm d.gap_hi G
  have quad := Energy.quadratic_five s w A d even c r cmp
  have main := b.covers_five d
  apply (Marked.negative g u).not_ge
  rw [u.cluster_sum]
  change -5.70*s.fee*s.V ≤ u.G + s.γ*s.energy k +
    (0.010*s.energy k + 0.5*x + 0.20*y) at gap'
  change 0 ≤ u.E + (0.01001*s.energy k + 0.3*x + 0.05*y) at ex
  change 0.041018*s.energy k + x + 0.25*y - price ≤ u.quadratic at quad
  linarith only [main,quad,gap',ex,hx]

theorem exclusion (f : Families chosen) : Exclusion := by
  intro s g d hv
  obtain ⟨k,p,c,even,hc,h⟩ := f s.V ⟨hv,d.var_le⟩
  have M := chosen_model chosen s.a s.b s.h s.w s.p s.sol s.slope
  let w := M.corners s
  have D : Domain (exactSource chosen exactPair.2) (front s w) :=
    domain_of_corners_core_five s w rfl rfl d
  obtain ⟨W,B⟩ := h _ D (extended D) rfl
  have n := (near_of_arc Enclose.verified_residuals.narrow.toTables.arc s).2
  apply exclude s w chosen g d M.order M.residual _ even hc W B
  exact fun _ a o r hr ↦ Joint.signal_bound (Forms.regular s w chosen) n M.fit hr
    (IntegerAxes.signs r hr) (Panels.chosen_bounds r hr) a o

end Spill
end Ruler170.Affine

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.Wirtinger.Trace.IntegerAxes
open Ruler170.Localization.Drift Ruler170.Affine.Spill

theorem erdos170.spill_lower (l : AtFive Short.answer) (f : Families chosen) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) :=
  erdos170.five_lower l (exclusion f)

theorem erdos170.spill_value (l : AtFive Short.answer) (f : Families chosen) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.five_value l (exclusion f)

end Erdos170
open Erdos170 Ruler170.Affine.Spill
#print Families
#print Point
#check @exclusion
#check @erdos170.spill_lower
#check @erdos170.spill_value
#print axioms exclusion
#print axioms erdos170.spill_lower
#print axioms erdos170.spill_value
