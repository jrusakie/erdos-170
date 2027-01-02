module

public import Ruler170.TraceAdjointOrder

/-!
# Positivity of the adjoint out to 1.2

In the first strip to the right of 1, every argument that matters
is still in the original support. Its upper bound then suffices for
the second strip. Only the interval [0,x-1] pays for the jump of h.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section

namespace Ruler170.Stationary.Solution
open Ruler170.Borel
variable {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w)

theorem extension_on {t : ℝ} (l : 0 ≤ t) (u : t ≤ 1) : S.extension.val t = w t := by
  rw [S.extension_agrees t (by rwa [abs_of_nonneg l]),abs_of_nonneg l]

theorem tail_integrable (x : ℝ) : Integrable (fun t ↦ S.extension.val t * h (x-t)) := by
  obtain ⟨K,H⟩ := (good S.extension).bdd
  exact (S.1.integrable.comp_sub_left x).bdd_mul (c := K)
    (good S.extension).meas.aestronglyMeasurable
    (ae_of_all _ fun t ↦ (Real.norm_eq_abs _).trans_le (H t))

theorem tail_equation {x : ℝ} (e : x ∈ Icc b 1.2) :
    a*S.extension.val x + (∫ t, S.extension.val t * h (x-t)) = 1 := by
  have E := S.extension_recurrence x e
  rw [← integral_sub_left_eq_self (fun y ↦ h y * S.extension.val (x-y)) volume x] at E
  simpa only [sub_sub_cancel,mul_comm (h _)] using E

theorem tail_top {x : ℝ} (e : x ∈ Icc 1 (1+b)) : S.extension.val x ≤ w 1 := by
  have G := S.tail_equation (x := 1) ⟨axis_one S.1.start,by norm_num⟩
  rw [S.extension_on zero_le_one le_rfl] at G
  have E := S.tail_equation (x := x)
    ⟨(axis_one S.1.start).trans e.1,by linarith only [e.2,(axis_bounds S.1.start).2]⟩
  have M : (∫ t, S.extension.val t * h (1-t)) ≤ ∫ t, S.extension.val t * h (x-t) := by
    refine integral_mono (S.tail_integrable 1) (S.tail_integrable x) fun t ↦ ?_
    dsimp only
    rcases lt_or_ge t 0 with k|k
    · rw [S.1.off _ (fun u ↦ by linarith only [k,u.2]),
        S.1.off _ (fun u ↦ by linarith only [k,u.2,e.1])]
    rcases lt_or_ge t b with m|m
    · rw [S.extension_left t (by rwa [abs_of_nonneg k]),zero_mul,zero_mul]
    rcases le_or_gt t 1 with n|n
    · rw [S.extension_on k n]
      exact mul_le_mul_of_nonneg_left (S.1.monotone
        (show 1-t ∈ Iic 1 from sub_le_self _ k)
        (show x-t ∈ Iic 1 by change x-t ≤ 1; linarith only [m,e.2])
        (sub_le_sub_right e.1 t)) (S.w_box t).1
    rw [S.1.off _ (fun u ↦ by linarith only [n,u.1,S.1.start_pos]),
      S.1.off _ (fun u ↦ by linarith only [n,u.1,e.2])]
  exact le_of_mul_le_mul_left (by linarith only [E,G,M]) S.1.atom_pos

theorem tail_point {x : ℝ} (e : x ∈ Icc 1 1.2) (t : ℝ) :
    S.extension.val t * h (x-t) - S.extension.val t * h (1-t) ≤
      1.35*(h (x-t)-h (1-t)) + strip 0 (x-1) 2.16 t := by
  have P := strip_pos (l := 0) (u := x-1) (show (0:ℝ) ≤ 2.16 by norm_num) t
  rw [← mul_sub]
  rcases lt_or_ge t 0 with k|k
  · rw [S.1.off _ (fun u ↦ by linarith only [k,u.2,e.1]),
      S.1.off _ (fun u ↦ by linarith only [k,u.2]),sub_zero,mul_zero,mul_zero,zero_add]
    exact P
  rcases lt_or_ge t (x-1) with m|m
  · rw [S.extension_on k (by linarith only [m,e.2]),S.1.off _ (fun u ↦ by
      linarith only [m,u.2]),strip,indicator_of_mem (show t ∈ Icc 0 (x-1) from ⟨k,m.le⟩)]
    linarith only [mul_nonneg (S.w_box t).1 (S.1.nonneg (1-t)),S.h_top (1-t)]
  rcases le_or_gt t (1+b) with l|l
  · have u : S.extension.val t ≤ 1.35 := by
      rcases le_total t 1 with z|z
      · rw [S.extension_on k z]; exact (S.w_box t).2
      exact (S.tail_top ⟨z,l⟩).trans (S.w_box 1).2
    have H := S.1.monotone (show 1-t ∈ Iic 1 from sub_le_self _ k)
      (show x-t ∈ Iic 1 by change x-t ≤ 1; linarith only [m]) (sub_le_sub_right e.1 t)
    exact (mul_le_mul_of_nonneg_right u (sub_nonneg.mpr H)).trans (le_add_of_nonneg_right P)
  have B := (axis_bounds S.1.start).1
  rw [S.1.off _ (fun u ↦ by linarith only [l,e.2,B,u.1]),
    S.1.off _ (fun u ↦ by linarith only [l,B,u.1]),sub_zero,mul_zero,mul_zero,zero_add]
  exact P

theorem tail_rise {x : ℝ} (e : x ∈ Icc 1 1.2) :
    a*(w 1 - S.extension.val x) ≤ 2.16*(x-1) := by
  have G := S.tail_equation (x := 1) ⟨axis_one S.1.start,by norm_num⟩
  rw [S.extension_on zero_le_one le_rfl] at G
  have E := S.tail_equation (x := x) ⟨(axis_one S.1.start).trans e.1,e.2⟩
  have H := S.1.integrable.comp_sub_left x
  have F := S.1.integrable.comp_sub_left 1
  have D : Integrable (fun t ↦ 1.35*(h (x-t)-h (1-t))) := (H.sub F).const_mul _
  have C := strip_int 0 (x-1) 2.16
  have M := integral_mono ((S.tail_integrable x).sub (S.tail_integrable 1))
    (D.add C) (S.tail_point e)
  rw [integral_sub' (S.tail_integrable x) (S.tail_integrable 1),
    integral_add' D C,integral_const_mul,integral_sub H F,integral_sub_left_eq_self,
    integral_sub_left_eq_self,strip_eval (sub_nonneg.mpr e.1)] at M
  linarith only [E,G,M]

theorem extension_tail {x : ℝ} (e : x ∈ Icc 1 1.2) : 0.089 ≤ S.extension.val x := by
  have P := mul_le_mul_of_nonneg_left S.w_end S.1.atom_pos.le
  apply le_of_mul_le_mul_left _ S.1.atom_pos
  linarith only [P,S.tail_rise e,(Enclose.verified_residuals.narrow.toTables.narrow S).1,e.2]

theorem extension_inner {x : ℝ} (e : x ∈ Icc b 1) : 0.159 ≤ S.extension.val x := by
  rw [S.extension_on (S.1.start_pos.le.trans e.1) e.2]
  have E := Enclose.v_range _ (S.freeze_info e).1
  linarith only [(abs_le.mp (S.w_close x e)).1,E.1]

theorem extension_floor (x : ℝ) (e : x ∈ Icc b 1.2) : 0.089 ≤ S.extension.val x := by
  rcases le_total x 1 with z|z
  · exact le_trans (by norm_num) (S.extension_inner ⟨e.1,z⟩)
  exact S.extension_tail ⟨z,e.2⟩

end Ruler170.Stationary.Solution
open Ruler170.Stationary.Solution
#check @extension_floor
#print axioms tail_top
#print axioms tail_rise
#print axioms extension_tail
#print axioms extension_floor
