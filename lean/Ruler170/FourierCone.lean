module

public import Ruler170.FourierQuote

/-! Conos del extremo izquierdo con una cota local del exceso. -/

@[expose] public section
open Real MeasureTheory Set
namespace Ruler170.Harmonic.Laplace
open Ruler170.Borel Ruler170.Branches Ruler170.Branches.Trees Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Even Ruler170.Branches.Trees.CosInt SparseRulers

namespace Secants
open Spline

noncomputable section

theorem right_loss {x : ℝ} (h : x ∈ Icc (0.7:ℝ) 1) : 1.2172 ≤ loss freq x := by
  have a : cos (freq*x) ≤ cos freq := by
    rw [← cos_sub_two_pi (freq*x),← cos_sub_two_pi freq,
      ← cos_neg (freq*x-2*π),← cos_neg (freq-2*π)]
    apply cos_le_cos_of_nonneg_of_le_pi
    · linarith only [band.2.1]
    · have r := mul_le_mul_of_nonneg_left h.1 freq_pos.le
      unfold freq at r ⊢
      linarith only [r,pi_lt_d6]
    linarith only [mul_le_of_le_one_right freq_pos.le h.2]
  unfold loss score
  linarith only [a,cosine.2]

variable {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)

include hf hc

theorem tail_charge : (fold μ).real (Icc 0.7 1) ≤ 0.0019 := by
  have h : 1.2172*(fold μ).real (Icc 0.7 1) ≤ ∫ x, loss freq x ∂fold μ := by
    rw [← closed_eval]
    change 1.2172*(∫ x, (closed 0.7 1).val x ∂fold μ) ≤ _
    rw [← integral_const_mul]
    apply integral_mono (((closed 0.7 1).property.integrable _).const_mul _)
      ((good_loss freq).integrable _)
    intro x
    change 1.2172*(Icc (0.7:ℝ) 1).indicator (fun _ ↦ (1:ℝ)) x ≤ loss freq x
    by_cases w : x ∈ Icc (0.7:ℝ) 1
    · rw [indicator_of_mem w,mul_one]; exact right_loss w
    rw [indicator_of_notMem w,mul_zero]
    exact loss_nonneg _ _
  linarith only [h,(mass_bounds hf hc).2.2.2.2.2]

theorem tapered {t u v p q : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hv : u < v)
    (e : t+v ≤ 0.3) (a : 0 ≤ p) (b : 0 < q)
    (d : p*(t+v-u+0.00095) ≤ q*t) :
    p*(μ.real (Ico 0 v) - μ.real (Ico 0 u)) ≤ q*μ.real (Ico 0 t) := by
  have h : (fold μ).real (Icc (1-t-v) 1) ≤ 0.0019 :=
    (measureReal_mono (Icc_subset_Icc_left (by linarith only [e]))).trans (tail_charge hf hc)
  have f := (cones hf ht (by linarith) hu hv (by linarith) h (div_nonneg a b.le)
    (by rw [div_mul_eq_mul_div,div_le_iff₀ b]; linarith only [d])).1
  rw [div_mul_eq_mul_div,div_le_iff₀ b,mul_comm _ q] at f
  apply le_trans _ f
  apply mul_le_mul_of_nonneg_left _ a
  have dj : Disjoint (Ico 0 u) (Ico u v) :=
    disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2.not_ge h₂.1
  have m := measureReal_union (μ := μ) dj measurableSet_Ico
  rw [Ico_union_Ico_eq_Ico hu hv.le] at m
  rw [m,add_sub_cancel_left]
  exact measureReal_mono Ico_subset_Icc_self

end

end Secants
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace.Secants
#check @tapered
#print axioms right_loss
#print axioms tail_charge
#print axioms tapered
