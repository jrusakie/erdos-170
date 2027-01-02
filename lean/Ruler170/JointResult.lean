module

public import Ruler170.JointEstimate
public import Ruler170.DriftResult
import all Ruler170.TreeCoreLine

/-! Comparación directa sin la cota escalar separada del bloque perpendicular. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open SparseRulers Reduction Ruler170.Forms IntegerAxes
namespace Energy

def Uniform (c : Recipe) : Prop :=
  ∀ f, Signal f → c.supported f → ∀ r ∈ Second,
    0.00593 * Spectral.weight f ≤ c.value 0.6219 r f

variable {k : Tilt} {p : Profiles k} {price : ℝ}

theorem quadratic (s : Setting) (w : Corners s) (A : Axes) (d : Localization.Core s.a s.b s.μ)
    (even : p.Even) (h : LossCap p s.V price) (e : ResidualTests s.b s.h s.p)
    (cmp : Uniform (recipe s w A)) :
    0.041018*s.energy k + p.horizontal A s + 0.25*p.vertical A s - price ≤
      (s.tests_core d k w).quadratic := by
  obtain ⟨l,n⟩ := near_of_arc Enclose.verified_residuals.narrow.toTables.arc s
  have b : 0.16 ≤ s.b := le_trans (by norm_num) n.lower
  let F := s.components p.T
  let σ := distribution F
  let u := s.tests_core d k w
  have fin : IsFiniteMeasure σ := finite_distribution (s.regular p.T)
  have waves : u.Wave σ := s.lag_wave p.match_H u rfl
  have samples : Samples σ F := canonical (s.regular p.T) (fun i ↦ (s.valid p.T i).good)
  have m : σ.real univ = s.energy k := waves.mass
  have C : Spectral.charge s.b σ ≤ 0.1582*s.energy k := by
    rw [← m]
    exact samples.charge_of_components fun i ↦ Schur.charge_bound s.b b (F i)
      (s.valid p.T i) (supported p s w A i)
  have low : LowVertices u.fixedForm u.slopeForm (level σ) (pair s.b σ-radius*s.energy k)
      (0.041*s.energy k + p.horizontal A s + 0.25*p.vertical A s + 0.00593*s.energy k) := by
    intro r hr
    change u.needed (p.horizontal A s) (p.vertical A s) + 0.00593*s.energy k ≤
      u.trialForm σ 0.6219 r
    rw [add_comm,← le_sub_iff_add_le]
    rw [form_sum_core p s w A d even,← samples.sum.trans m,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ cmp (F i) (s.valid p.T i) (supported p s w A i) r hr
  have t := abs_le.mp (s.shift_cap_core d l)
  have a := apply_low_margin m C (d.var_le.trans (by norm_num)) (s.lo_core d) d.high
    (s.low_beta_core d) (show s.β ≤ 0.0071 by linarith only [t.2]) (h.bound s d l e) low
  rw [u.split_form,waves.front,waves.density]
  refine le_trans ?_ a
  change _ ≤ _ - floorLoss s.V * _ - _
  unfold floorLoss
  split <;> linarith only [s.norm_nonneg k]

theorem combine_mass (s : Setting) (w : Corners s) (A : Axes) (hf : Feasible s.μ)
    (d : Localization.Core s.a s.b s.μ) (h : hill w) (r : ResidualTests s.b s.h s.p)
    (cmp : Uniform (Forms.recipe s w A)) {k : Tilt} {p : Profiles k} {price : ℝ}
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
  have quad := quadratic s w A d even c r cmp
  have main := b.covers d
  apply mass_of_nonneg hf u
  rw [u.cluster_sum]
  change -5.70*s.fee*s.V ≤ u.G + s.γ*s.energy k +
    (0.010*s.energy k + 0.5*x + 0.20*y) at gap'
  change 0 ≤ u.E + 0.00107*s.energy k + (0.00894*s.energy k + 0.3*x + 0.05*y) at ex
  change 0.041018*s.energy k + x + 0.25*y - price ≤ u.quadratic at quad
  linarith only [main,quad,gap',ex,hx]

theorem local_mass (f : ValueFamilies chosen)
    (test : ∀ r ∈ Second, UpperTest ((plan chosenTable).sign 0.6219 r))
    (bounds : ∀ r ∈ Second, ((plan chosenTable).kernel 0.6219 r).operator.Bound 0.00382) (s : Setting) (hf : Feasible s.μ)
    (d : Localization.Core s.a s.b s.μ) (hv : 0 < s.V) :
    s.m ≤ s.μ.real (Icc 0 1) := by
  obtain ⟨k,p,c,even,hc,h⟩ := f s.V ⟨hv,d.var_le⟩
  have M := chosen_model chosen s.a s.b s.h s.w s.p s.sol s.slope
  let w := M.corners s
  have D : Domain (exactSource chosen exactPair.2) (front s w) :=
    domain_of_corners_core s w rfl rfl d
  obtain ⟨W,B⟩ := h _ D (extended D) rfl
  have n := (near_of_arc Enclose.verified_residuals.narrow.toTables.arc s).2
  apply combine_mass s w chosen hf d M.order M.residual _ even hc W B
  exact fun _ a o r hr ↦ Joint.signal_bound (Forms.regular s w chosen) n M.fit hr
    (test r hr) (bounds r hr) a o

end Energy
end Ruler170.Affine

namespace Erdos170
open Ruler170 Ruler170.Wirtinger.Trace Ruler170.Wirtinger.Trace.IntegerAxes
open Ruler170.Localization.Drift Ruler170.Exact Ruler170.PolynomialTrial Ruler170.Shares

theorem erdos170.compare_joint
    (test : ∀ r ∈ Second, UpperTest ((plan chosenTable).sign 0.6219 r))
    (bounds : ∀ r ∈ Second, ((plan chosenTable).kernel 0.6219 r).operator.Bound 0.00382)
    (f : Affine.ValueFamilies chosen) : Compare :=
  Affine.Energy.local_mass f test bounds

theorem erdos170.joint_value (l : Localize)
    (test : ∀ r ∈ Second, UpperTest ((plan chosenTable).sign 0.6219 r))
    (bounds : ∀ r ∈ Second, ((plan chosenTable).kernel 0.6219 r).operator.Bound 0.00382)
    (f : Affine.ValueFamilies chosen) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.seven_value l (erdos170.compare_joint test bounds f)

end Erdos170
open Erdos170 Ruler170.Affine.Energy
#check @quadratic
#check @erdos170.compare_joint
#check @erdos170.joint_value
#print axioms quadratic
#print axioms combine_mass
#print axioms erdos170.compare_joint
#print axioms erdos170.joint_value
