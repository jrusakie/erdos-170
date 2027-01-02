module

public import Ruler170.ReserveShiftW

/-! Las traslaciones en h∗W y en la suma de las dos orientaciones de Y. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Reserve
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact



theorem both_as_right (u : Front) :
    Borel.both u.H u.Y = right u.H (rev u.Y+u.Y) := by
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [Borel.both,add_val,← left_read,← right_read,← right_read,Front.H,
    signed_read,signed_read,signed_read]
  rw [← integral_add (Borel.product u.primal.integrable _) (Borel.product u.primal.integrable _)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [mirrorAt_apply,add_val]
  change u.h y * u.Y.val (y-x) + u.h y * u.Y.val (x-y) =
    u.h y * (u.Y.val (-(x-y)) + u.Y.val (x-y))
  rw [neg_sub,mul_add]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem Y_all (x : ℝ) : |u.Y.val x| ≤ 9 := by
  by_cases a : x ∈ Icc u.b 1.2
  · rcases le_total x 1 with b|b
    · exact ((y_bounds d).size _ ⟨a.1,b⟩).trans (by norm_num)
    exact (y_bounds d).tail _ ⟨b,a.2⟩
  rw [(extended d).offY _ a]
  norm_num

theorem h_convolution {x z c : ℝ} (p : 0 ≤ z) (l : 0 ≤ x) (r : x+z ≤ 1.16)
    (f : Test) (n : 0 ≤ c) (m : ∀ s, |s| ≤ 1 → |f.val s| ≤ c) :
    |inc (right u.H f).val z x| ≤ c*(3.2*z) := by
  have E (a : ℝ) : (right u.H f).val a = ∫ y, u.h y*f.val (a-y) :=
    AtZero.low_eval (f := u.hT) u.primal.integrable f _
  have P := u.primal.integrable
  rw [inc,E,E,← integral_add_right_eq_self (fun y ↦ u.h y*f.val (x+z-y)) z]
  simp only [add_sub_add_right_eq_sub]
  rw [← integral_sub (rev_int (P.comp_add_right z) f x) (rev_int P f x),← norm_eq_abs]
  refine (norm_integral_le_of_norm_le (((inc_piece u.primal p).integrable.abs).const_mul c)
    (ae_of_all _ fun y ↦ ?_)).trans ?_
  · rw [norm_eq_abs,← sub_mul,abs_mul,mul_comm]
    by_cases h : |x-y| ≤ 1
    · exact mul_le_mul_of_nonneg_right (m _ h) (abs_nonneg _)
    have a : ∀ t ∈ Icc y (y+z), u.h t = 0 := by
      intro t ht
      apply u.primal.off
      intro e
      exact h (abs_le.mpr ⟨by linarith only [l,ht.1,e.2],
        by linarith only [ht.2,r,e.1,(begin_bound d).1]⟩)
    rw [a _ ⟨le_add_of_nonneg_right p,le_rfl⟩,a _ ⟨le_rfl,le_add_of_nonneg_right p⟩,
      sub_self,abs_zero,mul_zero]
    exact mul_nonneg n (abs_nonneg _)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h_shift d p) n

theorem adj_step {x z : ℝ} (p : 0 ≤ z) (l : u.b ≤ x) (r : x+z ≤ 1.16) :
    |inc u.W.val z x| ≤ 7*z := by
  have M (s : ℝ) (h : |s| ≤ 1) : |u.W.val s| ≤ 1.35 := by
    obtain ⟨_,S⟩ := d.stationary
    rw [exactSource_eq A Z S d.variation] at d
    rw [d.first]
    change |S.extension.val s| ≤ _
    rw [S.extension_agrees _ h,abs_of_nonneg (S.w_box _).1]
    exact (S.w_box _).2
  have H := h_convolution d p ((AtZero.start d).le.trans l) r u.W (by norm_num) M
  have Q (s : ℝ) (h : s ∈ Icc u.b 1.2) : u.a * u.W.val s + (right u.H u.W).val s = 1 := by
    rw [show (right u.H u.W).val s = ∫ y, u.h y*u.W.val (s-y) from
      AtZero.low_eval (f := u.hT) u.primal.integrable u.W _]
    exact (extended d).adjoint s h
  have D : u.a*inc u.W.val z x = -inc (right u.H u.W).val z x := by
    unfold inc
    linarith only [Q x ⟨l,by linarith only [p,r]⟩,
      Q (x+z) ⟨by linarith only [l,p],by linarith only [r]⟩]
  have C := mul_le_mul_of_nonneg_right (atom_band d).1 (abs_nonneg (inc u.W.val z x))
  rw [← abs_of_pos (show 0 < u.a by linarith only [(atom_band d).1]),← abs_mul,D,abs_neg] at C
  linarith only [C,H,p]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.both_as_right
#check @Reserve.Y_all
#check @Reserve.h_convolution
#check @Reserve.adj_step
#print axioms Reserve.both_as_right
#print axioms Reserve.Y_all
#print axioms Reserve.h_convolution
#print axioms Reserve.adj_step
