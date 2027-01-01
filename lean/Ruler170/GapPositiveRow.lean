module

public import Ruler170.GapMoving

/-! Control uniforme de la rama positiva de la correlación centrada. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

open Stationary Stationary.Solution Enclose

variable {a b : ℝ} {h w g : ℝ → ℝ} (S : Solution a b h w) (P : Variation a b h g)

theorem Entry.prefix_size {f : ℝ → ℝ} {F : Data} (e : Entry b f F) (l : b ∈ axis) (x : ℝ) :
    |∫ s in Iio x, f s| ≤ 6 := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((setIntegral_le_integral e.actual.integrable.norm (ae_of_all _ fun _ ↦ norm_nonneg _)).trans (by
      simp only [Real.norm_eq_abs]
      exact (e.actual.size_le l (by norm_num) e.top).trans (by norm_num)))

def prefixMix (β t : ℝ) := partialRow forward (b₀+t) + β * partialRow slope (b₀+t)
def positiveRow (β t : ℝ) := headPlus β t + beginX β * prefixMix β t

include S P in
theorem prefix_error (β t : ℝ) (hb : |β| ≤ 1) (ht : t ≤ 1) :
    let I := ∫ x in Iio (b+t), h x + β*g x
    |I| ≤ 12 ∧ |I - prefixMix β t| ≤ 4e-13 := by
  have B := primal_entry S
  have G := slope_entry S P
  dsimp only
  rw [integral_add B.actual.integrable.integrableOn
    (G.actual.integrable.integrableOn.const_mul β),integral_const_mul]
  constructor
  · apply (abs_add_le ..).trans
    rw [abs_mul]
    exact (add_le_add (B.prefix_size S.1.start _)
      (mul_le_mul hb (G.prefix_size S.1.start _) (abs_nonneg _) zero_le_one)).trans (by norm_num)
  have C := mul_le_mul hb (G.moving S ht) (abs_nonneg _) zero_le_one
  rw [← abs_mul,abs_le] at C
  rw [prefixMix,abs_le]
  constructor <;> linarith only [abs_le.mp (B.moving S ht),C]

theorem positive_table {β t : ℝ} (hb : |β| ≤ 0.01) (ht : t ∈ Icc (0:ℝ) 0.271) :
    |centered β t - positiveRow β t| ≤ 4e-11 := by
  have E := verified_residuals.narrow.toTables
  obtain ⟨a,b,h,w,S⟩ := E.arc.solve
  obtain ⟨g,P⟩ := (E.variation S.1).exists
  have l := hb.trans (by norm_num : (0.01:ℝ) ≤ 1)
  have r := prefix_error S P β t l (ht.2.trans (by norm_num))
  have p := begin_error S P l
  have m : |w b - β*Yinside S P b| ≤ 1 := by
    unfold beginX at p
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp p,abs_le.mp hb]
  have F := Jets.simple m r.1 ((abs_sub_comm ..).trans_le p) ((abs_sub_comm ..).trans_le r.2)
  rw [centered_eq S P,positiveRow,abs_le]
  constructor <;> linarith only [abs_le.mp (forward_table l ht),abs_le.mp F]

theorem negative_centered {β t : ℝ} (hb : |β| ≤ 0.01) (ht : t ∈ Icc (0:ℝ) 0.16) :
    |centered β (-t) - (negativeRow β t - tailPrimitive β 0)| ≤ 5e-10 := by
  rw [centered_left _ (neg_nonpos.mpr ht.1)]
  exact negative_table hb ht

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.prefix_error
#check @Gap.positive_table
#check @Gap.negative_centered
#print axioms Gap.prefix_error
#print axioms Gap.positive_table
#print axioms Gap.negative_centered
