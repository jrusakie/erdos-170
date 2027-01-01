module

public import Ruler170.ReserveShiftP

/-! El coste de trasladar p∗W incluye ambas discontinuidades del núcleo par. -/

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


open Stationary.Solution

theorem rev_int {f : ℝ → ℝ} (F : Integrable f) (g : Test) (x : ℝ) :
    Integrable (fun y ↦ f y * g.val (x-y)) := by
  simpa only [mirrorAt_apply] using Borel.product F (mirrorAt x g)

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem kappa_step {x z : ℝ} (p : 0 ≤ z) (l : 0 ≤ x) (r : x+z ≤ 1.16) :
    |inc (right u.P u.W).val z x| ≤ 24*z := by
  have I (a : ℝ) : Integrable (fun y ↦ Shift.slab a z (x-y)) :=
    (strip_int (a-z) a 1).comp_sub_left x
  have J (a : ℝ) : (∫ y, Shift.slab a z (x-y)) = z := by
    rw [integral_sub_left_eq_self,Shift.slab,strip_eval (sub_le_self _ p)]
    ring
  have F (s : ℝ) : (right u.P u.W).val s = ∫ y, u.p y*u.W.val (s-y) :=
    AtZero.low_eval (f := u.pT) u.slope.integrable u.W _
  have P := u.slope.integrable
  have T : Integrable (fun y ↦ Shift.slab u.b z (x-y)+Shift.slab (-u.b) z (x-y)) :=
    (I u.b).add (I (-u.b))
  rw [inc,F,F,← integral_sub (rev_int P _ _) (rev_int P _ _),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((P.abs.const_mul (8.2*z)).add
    (T.const_mul (0.162*5.284))) (ae_of_all _ fun y ↦ ?_)).trans ?_
  · simp only [norm_eq_abs,Pi.add_apply,← mul_sub,abs_mul]
    have n := add_nonneg (Shift.slab_nonneg u.b z (x-y)) (Shift.slab_nonneg (-u.b) z (x-y))
    by_cases h : y ∈ Icc u.b 1
    · obtain ⟨_,S⟩ := d.stationary
      have m : -1 ≤ x-y := by linarith only [l,h.2]
      have t : x-y+z ≤ 1 := by linarith only [r,(begin_bound d).1,h.1]
      have E := Shift.seed_steps S (Shift.knot d S) (x-y) z p m t
      have B := S.p_top d.variation y
      rw [exactSource_eq A Z S d.variation] at d
      rw [d.first,show x+z-y = x-y+z by ring,abs_sub_comm]
      change |u.p y| * |S.extension.val (x-y)-S.extension.val (x-y+z)| ≤ _
      rw [S.extension_agrees _ (abs_le.mpr ⟨m,by linarith only [p,t]⟩),
        S.extension_agrees _ (abs_le.mpr ⟨by linarith only [m,p],t⟩)]
      rw [S.seed_eval,S.seed_eval] at E
      linarith only [mul_le_mul_of_nonneg_left E (abs_nonneg (u.p y)),
        mul_le_mul_of_nonneg_right B n]
    rw [u.slope.off y h,abs_zero,zero_mul,mul_zero,zero_add]
    exact mul_nonneg (by norm_num) n
  simp only [Pi.add_apply]
  rw [integral_add (P.abs.const_mul _) (T.const_mul _),integral_const_mul,
    integral_const_mul,integral_add (I _) (I _),J,J]
  have C := p_area d
  unfold Stationary.size at C
  linarith only [mul_le_mul_of_nonneg_right C p,p]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.rev_int
#check @Reserve.kappa_step
#print axioms Reserve.rev_int
#print axioms Reserve.kappa_step
