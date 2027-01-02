module

public import Ruler170.CylinderOneAtom

/-!
# The top row already supplies length in the last cell
-/

@[expose] public section
open MeasureTheory Measure Finset
open scoped ENNReal NNReal
noncomputable section
namespace Ruler170.Cylinder
open SparseRulers Histogram Ruler170.Bands Ruler170.Dual

variable {ι : Type*} [Fintype ι] (site : ι → ℕ) (h : ℕ)

theorem tile :
    Histogram.strip (1/((h+1:ℕ):ℝ)) h = endStrip ((h:ℝ)/(h+1)) := by
  unfold Histogram.strip Histogram.seg endStrip
  push_cast
  rw [mul_one_div,← add_div,div_self (by positivity)]

theorem density :
    ((fiber site h).card:ℝ≥0) • endStrip ((h:ℝ)/(h+1)) ≤
      Histogram.base site (1/((h+1:ℕ):ℝ)) := by
  have E :
      ∑ i ∈ fiber site h, Histogram.strip (1/((h+1:ℕ):ℝ)) (site i) =
      ∑ _i ∈ fiber site h, endStrip ((h:ℝ)/(h+1)) := by
    refine sum_congr rfl fun i hi ↦ ?_
    have e : site i = h := (mem_filter.mp hi).2
    rw [e,tile]
  rw [sum_const,← Nat.cast_smul_eq_nsmul ℝ≥0] at E
  rw [← E]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ ↦ bot_le)

theorem scaled {a u : ℝ≥0} (e : 1 ≤ (a:ℝ)*u*(fiber site h).card) :
    endStrip ((h:ℝ)/(h+1)) ≤ a • u • Histogram.base site (1/((h+1:ℕ):ℝ)) := by
  have C : (1:ℝ≥0) ≤ a*u*((fiber site h).card:ℝ≥0) := by exact_mod_cast e
  have H := density site h
  rw [smul_smul]
  intro s
  specialize H s
  rw [smul_apply,ENNReal.smul_def,smul_eq_mul] at H ⊢
  have K : (1:ℝ≥0∞) ≤ ((a*u:ℝ≥0):ℝ≥0∞) * ((↑(fiber site h).card:ℝ≥0):ℝ≥0∞) := by
    rw [← ENNReal.coe_mul]
    exact_mod_cast C
  refine le_trans ?_ (mul_le_mul_right H _)
  rw [← mul_assoc]
  exact le_mul_of_one_le_left' K

end Ruler170.Cylinder
#print axioms Ruler170.Cylinder.scaled
