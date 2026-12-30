module

public import Ruler170.JetNear

/-!
# Compact support in the part of each convolution that is used
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

theorem dominates {f : ℝ → ℝ} {M : ℝ}
    (e : ∀ᵐ x ∂volume, |f x| ≤ (Icc (0:ℝ) 2).indicator (fun _ ↦ M) x) :
    |∫ x, f x| ≤ 2*M := by
  have B : Integrable ((Icc (0:ℝ) 2).indicator (fun _ ↦ M)) := by
    exact (integrableOn_const isCompact_Icc.measure_ne_top).integrable_indicator measurableSet_Icc
  rw [← Real.norm_eq_abs]
  have C := norm_integral_le_of_norm_le B (show ∀ᵐ x ∂volume,
      ‖f x‖ ≤ (Icc (0:ℝ) 2).indicator (fun _ ↦ M) x by simpa [Real.norm_eq_abs] using e)
  rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
    smul_eq_mul] at C
  simpa using C

namespace Near

variable {u v : Train} {s r : ℤ} {f g : ℝ → ℝ} {M N a b : ℝ}
    (F : Near u s f M a) (G : Near v r g N b)

include F in
theorem pos : 0 ≤ M := (abs_nonneg _).trans (F.size 0 (by norm_num))

include F G

theorem off (t x : ℝ) (e : x < 0 ∨ t-x < 0) : f x * g (t-x) = 0 := by
  rcases e with h|h
  · rw [F.left _ h,zero_mul]
  rw [G.left _ h,mul_zero]

theorem area {t : ℝ} (h : t ≤ 2) (x : ℝ) :
    |f x * g (t-x)| ≤ (Icc (0:ℝ) 2).indicator (fun _ ↦ M*N) x := by
  by_cases e : x ∈ Icc (0:ℝ) 2
  · rw [indicator_of_mem e,abs_mul]
    exact mul_le_mul (F.size _ e.2) (G.size _ (by linarith only [h,e.1])) (abs_nonneg _) F.pos
  have a : x < 0 ∨ t-x < 0 := by
    rw [Set.mem_Icc,not_and_or] at e
    rcases e with a|a <;> [left;right] <;> linarith
  rw [indicator_of_notMem e,F.off G t x a,abs_zero]

theorem integrable {t : ℝ} (h : t ≤ 2) : Integrable (fun x ↦ f x * g (t-x)) := by
  have C : Integrable ((Icc (0:ℝ) 2).indicator (fun _ ↦ M*N)) :=
    (integrableOn_const isCompact_Icc.measure_ne_top).integrable_indicator measurableSet_Icc
  apply Integrable.mono' C (F.meas.mul (G.meas.comp
    (measurable_const.sub measurable_id))).aestronglyMeasurable
  exact ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact F.area G h x

end Near

end

end Ruler170.Jets
#print axioms Ruler170.Jets.Near.integrable
