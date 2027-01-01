module

public import Ruler170.FilterScale

/-! Un solo sentido de las diferencias basta para la desigualdad de medidas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Filtration
open Wide.Kink




theorem kernel_neg (p : Pair) (a t : ℝ) :
    kernel p a (-t) = exp (-a*t)*kernel p a t := by
  rw [kernel,kernel,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Stationary.corr,Stationary.corr,← integral_const_mul,
    ← integral_add_right_eq_self (fun x ↦ p i x * tilted a (p i) (x+ -t)) t]
  apply integral_congr_ae
  filter_upwards with x
  simp only [add_neg_cancel_right,tilted]
  rw [show a*x = -a*t + a*(x+t) by ring,Real.exp_add]
  ring

def Signs (p : Pair) (b w : ℝ) := ∀ t ∈ Icc (0:ℝ) (2*w),
  0 ≤ kernel p b t ∧ kernel p b t ≤ 1.3*kernel p 0 t

variable {p : Pair} {r b w : ℝ}

theorem signs_all (s : ∀ i, Support w (p i)) (j : Signs p b w) (a : 0 ≤ b) (t : ℝ) :
    0 ≤ kernel p b t ∧ kernel p b t ≤ 1.3*kernel p 0 t := by
  have E (z : ℝ) (h : 0 ≤ z) :
      0 ≤ kernel p b z ∧ kernel p b z ≤ 1.3*kernel p 0 z := by
    rcases le_or_gt z (2*w) with l|l
    · exact j z ⟨h,l⟩
    have H (c : ℝ) : kernel p c z = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ integral_eq_zero_of_ae ?_
      filter_upwards with x
      change p i x * tilted c (p i) (x+z) = 0
      by_cases xh : x ∈ Icc (-w) w
      · have u : x+z ∉ Icc (-w) w := fun m ↦ by linarith only [m.2,xh.1,l]
        simp [tilted,(s i).off _ u]
      rw [(s i).off _ xh,zero_mul]
    simp only [H,mul_zero,le_refl,and_self]
  rcases le_total 0 t with l|l
  · exact E _ l
  obtain ⟨m,n⟩ := E (-t) (neg_nonneg.mpr l)
  have f : exp (-b * -t) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr a) (neg_nonneg.mpr l))
  rw [← neg_neg t,kernel_neg,kernel_even]
  exact ⟨mul_nonneg (exp_pos _).le m,(mul_le_of_le_one_left m f).trans n⟩

theorem zoom_valid (h : 0 < r) (s : ∀ i, Support w (p i)) (q : w*r ≤ 0.055)
    (m : squareMass p = 1) (j : Signs p (4*r) w) : Valid (zoom r p) := by
  have E (t : ℝ) := signs_all s j (by positivity) (t/r)
  have F (t : ℝ) : kernel (zoom r p) 4 t = kernel p (4*r) (t/r) / r := by
    simpa only [mul_div_cancel₀ _ h.ne'] using zoom_kernel h p 4 (t/r)
  refine ⟨fun i ↦ to_shape h (s i) q,(zoom_mass h p).trans m,?_,?_⟩
  · intro t
    rw [F]
    exact div_nonneg (E t).1 h.le
  intro t
  rw [F,zoom_plain h,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (E t).2 h.le

end Filtration

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Filtration.kernel_neg
#check @Filtration.signs_all
#check @Filtration.zoom_valid
#print axioms Filtration.kernel_neg
#print axioms Filtration.signs_all
#print axioms Filtration.zoom_valid
