module

public import Ruler170.SpillPayment
import all Ruler170.DriftTransport

/-! Comparación con la masa real del hueco y dos pruebas estáticas por extremo. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open Reduction IntegerAxes

/-- Una misma familia por varianza. Sólo las condiciones de la segunda línea
dependen del frente, una vez comprobados los dos extremos fijos. -/
def DirectProgram : Prop :=
  ∀ v ∈ Ioc (0:ℝ) 0.00001622, ∃ (k : Tilt) (p : Profiles k) (price : ℝ),
    p.Even ∧ Light k ∧ LossCap p v price ∧ FixedCosts p ∧
    ∀ u, Domain (exactSource chosen exactPair.2) u → Extended u → u.V = v →
      Rates u k ∧ (Edges fun a ↦ LawBound (atBeta u a) p) ∧ Bill u p price

theorem exclude_paid (s : Setting) (w : Corners s) (A : Axes) (g : Marked s.m s.μ)
    (d : LocalBounds s.a s.b s.μ) (h : hill w) (r : ResidualTests s.b s.h s.p)
    (cmp : Energy.Uniform (Forms.recipe s w A)) {k : Tilt} {p : Profiles k} {price : ℝ}
    (even : p.Even) (c : LossCap p s.V price)
    (pay : Payment (front s w) p A)
    (high : ∀ t ∈ Icc s.b 1, Point (front s w) p A t)
    (b : Bill (front s w) p price) : False := by
  let u := s.tests_core_five d k w
  let x := p.horizontal A s
  let y := p.vertical A s
  have hx : 0 ≤ x := projection_pos A.u (s.components p.T)
  have gap' := pay_gap d w h p A pay
  have ex := sufficient g d w p even A high
  unfold Share.joint at gap' ex
  rw [s.power_eq_core_five d w p.match_H] at gap' ex
  have quad := Energy.quadratic_five s w A d even c r cmp
  have main := b.covers_five d
  apply (Marked.negative g u).not_ge
  rw [u.cluster_sum]
  change -5.70*s.fee*s.V ≤ u.G + s.γ*s.energy k +
    (0.010*s.energy k + 0.5*x + 0.20*y) at gap'
  change 0 ≤ u.E + (0.01001*s.energy k + 0.3*x + 0.05*y) at ex
  change 0.041018*s.energy k + x + 0.25*y - price ≤ u.quadratic at quad
  linarith only [main,quad,gap',ex,hx]

theorem direct_exclusion (f : DirectProgram) : Exclusion := by
  intro s g d hv
  obtain ⟨k,p,c,even,L,hc,fp,h⟩ := f s.V ⟨hv,d.var_le⟩
  have M := chosen_model chosen s.a s.b s.h s.w s.p s.sol s.slope
  let w := M.corners s
  have D : Domain (exactSource chosen exactPair.2) (front s w) :=
    domain_of_corners_core_five s w rfl rfl d
  obtain ⟨R,E,B⟩ := h _ D (extended D) rfl
  obtain ⟨low,close⟩ := fixed_costs D fp E
  have n := (near_of_arc Enclose.verified_residuals.narrow.toTables.arc s).2
  apply exclude_paid s w chosen g d M.order M.residual _ even hc
    (R.pay low D.gap.1) (high_of_close D even L close) B
  exact fun _ a o r hr ↦ Joint.signal_bound (Forms.regular s w chosen) n M.fit hr
    (IntegerAxes.signs r hr) (Panels.chosen_bounds r hr) a o

end Spill
end Ruler170.Affine

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.Wirtinger.Trace.IntegerAxes
open Ruler170.Localization.Drift Ruler170.Affine.Spill

theorem erdos170.direct_lower (l : AtFive Short.answer) (f : DirectProgram) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) :=
  erdos170.five_lower l (direct_exclusion f)

theorem erdos170.direct_value (l : AtFive Short.answer) (f : DirectProgram) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.five_value l (direct_exclusion f)

end Erdos170
open Erdos170 Ruler170.Affine.Spill
#print DirectProgram
#check @exclude_paid
#print axioms exclude_paid
#check @direct_exclusion
#check @erdos170.direct_lower
#check @erdos170.direct_value
#print axioms direct_exclusion
#print axioms erdos170.direct_lower
#print axioms erdos170.direct_value
