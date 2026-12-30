module

public import Ruler170.TraceAxisBudget
public import Ruler170.TraceAxisPrice

/-! Test de precio sin cocientes de energías y enlace con los ejes concretos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Wirtinger.Trace.IntegerAxes
open Ruler170.Forms Ruler170.Spectral Ruler170.Borel Ruler170.Shares

theorem contour_valid {k : Tilt} (p : Profiles k) (b : ℝ) (f g : Test) :
    Shares.Valid (Affine.contours p b f g) := by
  have E : Continuous fun z ↦ √(Borel.weight b z) := by unfold Borel.weight; fun_prop
  let l := b-p.width
  let r := 1+p.width
  have L := restricted (a := l) (b := r) (E.inv₀ (fun t ↦ (sqrt_pos_of_pos (weight_pos _ t)).ne'))
  have H := restricted (a := l) (b := r) E
  exact fun i ↦ Shares.plus (times L (filtered (p.N i) (Borel.good f)))
    (times H (filtered (p.N i) (Borel.good g)))

def feeTrial (p : Share) (L : Signals) (s t : Fin 2 → ℝ) :=
  ∑ i, (Spectral.weight (L i - s i • chosen.u - t i • chosen.v) / (4*p.r) +
    (s i)^2 / (4*p.x) + (t i)^2 / (4*p.y))

theorem price_iff (p : Share) (x : 0 < p.x) (y : 0 < p.y)
    {L : Signals} (h : Shares.Valid L) (c : ℝ) :
    p.price chosen L ≤ c ↔ ∃ s t : Fin 2 → ℝ, feeTrial p L s t ≤ c := by
  constructor
  · intro l
    choose s t e using fun i ↦ p.cost_min chosen x y (h i)
    exact ⟨s,t,(Finset.sum_congr rfl fun i _ ↦ (e i).symm).trans_le l⟩
  rintro ⟨s,t,e⟩
  exact le_trans (Finset.sum_le_sum fun i _ ↦ p.cost_trial chosen x y (h i) (s i) (t i)) e

theorem gap_iff {k : Tilt} (p : Profiles k) (b : ℝ) (f g : Test) (c : ℝ) :
    Shares.gap.price chosen (Affine.contours p b f g) ≤ c ↔
      ∃ s t : Fin 2 → ℝ, feeTrial Shares.gap (Affine.contours p b f g) s t ≤ c :=
  price_iff Shares.gap (by norm_num [Shares.gap]) (by norm_num [Shares.gap])
    (contour_valid p b f g) c

theorem excess_iff {k : Tilt} (p : Profiles k) (b : ℝ) (f g : Test) (c : ℝ) :
    Shares.excess.price chosen (Affine.contours p b f g) ≤ c ↔
      ∃ s t : Fin 2 → ℝ, feeTrial Shares.excess (Affine.contours p b f g) s t ≤ c :=
  price_iff Shares.excess (by norm_num [Shares.excess]) (by norm_num [Shares.excess])
    (contour_valid p b f g) c

end Ruler170.Wirtinger.Trace.IntegerAxes

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.PolynomialTrial Ruler170.Wirtinger.Trace
open Ruler170.Borel Ruler170.Wirtinger.Trace.IntegerAxes

variable (l : Localization.AfterLeft) {Z : Test} (d : ResponseData Z)
    {J : (plan Z).JetData} (h : J.Bounds)
    (tests : ∀ r ∈ Second, UpperTest ((plan Z).sign 0.6219 r))
    (f : ExactFamilies chosen)
include l d h tests f

theorem erdos170.axes_lower :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) :=
  erdos170.exact_lower l d (IntegerAxes.geometry h tests) f

theorem erdos170.axes_value :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.value_from_lower (erdos170.axes_lower l d h tests f)

end Erdos170
open Ruler170.Wirtinger.Trace.IntegerAxes Erdos170
#check @gap_iff
#check @erdos170.axes_lower
#check @erdos170.axes_value
#print axioms gap_iff
#print axioms excess_iff
#print axioms erdos170.axes_lower
#print axioms erdos170.axes_value
