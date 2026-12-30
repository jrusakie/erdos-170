module

public import Ruler170.TraceResponseTrial

/-! Carga interior para cualquier variación y coste de mover el argumento en la franja. -/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary.Solution
open Ruler170.Enclose Ruler170.Borel
variable {a b : ℝ} {h w p : ℝ → ℝ} (S : Solution a b h w)

theorem variation_seed (P : Variation a b h p) (x : ℝ) :
    (∫ y, p y * S.seed.val (x-y)) = symm w p x := by
  have H := P.piece
  have W := S.2.1.piece
  have A : Integrable (fun y ↦ p y * w (x-y)) := H.pair_int (W.integrable.comp_sub_left x)
  have B : Integrable (fun y ↦ p y * w (y-x)) := by
    simpa only [sub_eq_add_neg] using H.product W.integrable (-x)
  have C : Integrable (fun y ↦ w y * p (x-y)) := W.pair_int (H.integrable.comp_sub_left x)
  have D : Integrable (fun y ↦ w y * p (x+y)) := by
    simpa only [add_comm x] using W.product H.integrable x
  change (∫ y, p y * (w (x-y) + w (-(x-y)))) = _
  unfold symm
  simp_rw [neg_sub,mul_add]
  rw [integral_add A B,integral_add C D,
    ← integral_sub_left_eq_self (fun y ↦ p y*w (x-y)) volume x,
    ← integral_add_left_eq_self (fun y ↦ p y*w (y-x)) x]
  simp only [sub_sub_cancel,add_sub_cancel_left,mul_comm (w _)]

variable (P : Variation a b h p)
include S P

theorem load_inner {x : ℝ} (hx : x ∈ Icc b 1) :
    S.extension.val x + (∫ y, p y * S.extension.val (x-y)) = w x + symm w p x := by
  rw [S.extension_on (S.1.start_pos.le.trans hx.1) hx.2,← S.variation_seed P]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  by_cases e : y ∈ Icc b 1
  · have u : |x-y| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith only [hx.1,hx.2,e.1,e.2,S.1.start_pos]
    rw [S.extension_agrees _ u,S.seed_eval]
  rw [P.piece.off _ e,zero_mul,zero_mul]

theorem p_step {x y : ℝ} (l : b ≤ x) (e : x ≤ y) (r : y ≤ 1) :
    |p y-p x| ≤ 67.1*(y-x) := by
  have B := S.p_top P
  have X := P.eqn x ⟨l,e.trans r⟩
  have Y := P.eqn y ⟨l.trans e,r⟩
  unfold linear at X Y
  have E := S.corr_step P.piece B e
  have F := S.step_corr P.piece B e
  have G := S.h_step l e r
  have D : |a*(p y-p x)| ≤ (8.2+2*5.284*3.2)*(y-x) := by
    rw [mul_sub,abs_le]
    constructor <;> linarith only [X,Y,abs_le.mp E,abs_le.mp F,abs_le.mp G]
  rw [abs_mul,abs_of_pos S.1.atom_pos] at D
  have H := mul_le_mul_of_nonneg_right (verified_residuals.narrow.toTables.narrow S).1
    (abs_nonneg (p y-p x))
  linarith only [H,D,e]

theorem cross_load {x y : ℝ} (l : 0 ≤ x) (e : x ≤ y) (t : ℝ) :
    |w t * (p (t+y)-p (t+x))| ≤
      strip b 1 (1.35*67.1*(y-x)) t + strip (1-y) (1-x) (1.35*5.284) t := by
  have A := strip_pos (l := b) (u := 1)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 1.35*67.1) (sub_nonneg.mpr e)) t
  have B := strip_pos (l := 1-y) (u := 1-x) (by norm_num : (0:ℝ) ≤ 1.35*5.284) t
  by_cases ht : t ∈ Icc b 1
  · rw [abs_mul,abs_of_nonneg (S.w_box t).1]
    rcases le_or_gt (t+y) 1 with h|h
    · refine le_add_of_le_of_nonneg ?_ B
      rw [strip,indicator_of_mem ht,mul_assoc]
      have g := S.p_step P (ht.1.trans (le_add_of_nonneg_right l)) (add_le_add_right e t) h
      rw [add_sub_add_left_eq_sub] at g
      exact mul_le_mul (S.w_box t).2 g (abs_nonneg _) (by norm_num)
    rw [P.piece.off _ (fun z ↦ h.not_ge z.2),zero_sub,abs_neg]
    rcases le_or_gt (t+x) 1 with k|k
    · refine le_add_of_nonneg_of_le A ?_
      rw [strip,indicator_of_mem (show t ∈ Icc (1-y) (1-x) from
        ⟨by linarith only [h],by linarith only [k]⟩)]
      exact mul_le_mul (S.w_box t).2 (S.p_top P _) (abs_nonneg _) (by norm_num)
    rw [P.piece.off _ (fun z ↦ k.not_ge z.2),abs_zero,mul_zero]
    exact add_nonneg A B
  rw [S.2.1.off _ ht,zero_mul,abs_zero]
  exact add_nonneg A B

theorem corr_load {x y : ℝ} (l : 0 ≤ x) (e : x ≤ y) :
    |corr w p y - corr w p x| ≤ 84*(y-x) := by
  have W := S.2.1.piece
  rw [corr,corr,← integral_sub (W.product P.piece.integrable y) (W.product P.piece.integrable x),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((strip_int b 1 (1.35*67.1*(y-x))).add (strip_int (1-y) (1-x) (1.35*5.284)))
    (ae_of_all _ fun t ↦ ?_)).trans ?_
  · rw [Real.norm_eq_abs,← mul_sub]
    exact S.cross_load P l e t
  rw [integral_add' (strip_int ..) (strip_int ..),strip_eval (axis_one S.1.start),
    strip_eval (sub_le_sub_left e 1)]
  have B := mul_le_mul_of_nonneg_right (axis_bounds S.1.start).1 (sub_nonneg.mpr e)
  linarith only [B,e]

theorem symm_p_front {t : ℝ} (e : t < 2*b) : symm w p t = corr w p t := by
  unfold symm corr
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  by_cases u : x ∈ Icc b 1
  · rw [P.piece.off (t-x) (fun d ↦ by linarith only [d.1,e,u.1]),zero_add,add_comm t]
  rw [S.2.1.off x u,zero_mul,zero_mul]

theorem symm_p_shift {x : ℝ} (hx : x ∈ Icc b 1) :
    |symm w p x - symm w p (max b₀ x)| ≤ 2e-37 := by
  rcases le_or_gt b₀ x with e|e
  · rw [max_eq_right e,sub_self,abs_zero]
    norm_num
  have z : b₀ < 2*b := by linarith only [(axis_bounds centre_mem).2,(axis_bounds S.1.start).1]
  have C := S.corr_load P (S.1.start_pos.le.trans hx.1) e.le
  have H := (S.freeze_info hx).2.2
  rw [max_eq_left e.le] at H
  rw [max_eq_left e.le,S.symm_p_front P (e.trans z),S.symm_p_front P z,abs_sub_comm]
  linarith only [C,H]

end Ruler170.Stationary.Solution
open Ruler170.Stationary.Solution
#check @load_inner
#check @p_step
#check @symm_p_shift
#print axioms load_inner
#print axioms p_step
#print axioms symm_p_shift
