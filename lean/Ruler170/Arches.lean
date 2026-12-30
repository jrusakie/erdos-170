module

public import Ruler170.ArchPower
public import Ruler170.ArchPrice

/-! # The cosine-arch inequality from one window statement -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Harmonic
open SparseRulers

def amplitude (w a A : ℝ) := √(A^2 - ratio w * budget a)

theorem Arch.inequality {μ : Measure ℝ} [IsFiniteMeasure μ] {a z w g A : ℝ}
    (h : Arch w g a z) (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    (p : 0 ≤ A) (q : A ≤ μ.real (Icc 0 a)) :
    -price w g a z ≤
      -amplitude w a A * (∫ y, arch w g (y-z) ∂μ) + (∫ t, sharp w g a z t ∂fold μ)/2 := by
  let ν := μ.restrict (Icc 0 a)
  have s : ∀ᵐ x ∂ν, x ∈ Icc 0 a := ae_restrict_mem measurableSet_Icc
  have r : ν ≤ μ := restrict_le_self
  have j := h.charge hf r s
  have L := restrict_power hf hc r s h.cut.le (by linarith only [h.start,h.stop,h.rad]) h.pos
  have E : A ≤ ν.real univ := by rw [show ν.real univ = _ from measureReal_restrict_apply_univ _]; exact q
  have m : amplitude w a A ≤ √(power ν w) :=
    sqrt_le_sqrt (by linarith only [L,pow_le_pow_left₀ p E 2])
  have k : 0 ≤ ∫ y, arch w g (y-z) ∂μ := integral_nonneg (fun _ ↦ h.nn _)
  linarith only [j,mul_le_mul_of_nonneg_right m k]

end Ruler170.Harmonic
#print axioms Ruler170.Harmonic.Arch.inequality
