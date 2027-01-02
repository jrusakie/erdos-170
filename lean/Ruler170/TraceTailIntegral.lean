module

public import Ruler170.TraceTailBoxes

/-! Suma de la convolución de cola por bandas de la respuesta. -/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary.Solution
open Ruler170.Enclose Ruler170.Borel
variable {a b : ℝ} {h w p : ℝ → ℝ} (S : Solution a b h w)

def primitive (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0.16 : ℝ)..x, f t

theorem primitive_step {f : ℝ → ℝ} (F : Integrable f) {l r u v : ℝ} (h : l ≤ r)
    (e : ∀ t ∈ Icc l r, f t ∈ Icc u v) :
    primitive f r - primitive f l ∈ Icc ((r-l)*u) ((r-l)*v) := by
  have E : primitive f l + (∫ t in l..r, f t) = primitive f r :=
    intervalIntegral.integral_add_adjacent_intervals F.intervalIntegrable F.intervalIntegrable
  rw [← E,add_sub_cancel_left]
  constructor
  · have H := intervalIntegral.integral_mono_on h
      (intervalIntegrable_const (c := u)) F.intervalIntegrable (fun t ht ↦ (e t ht).1)
    rwa [intervalIntegral.integral_const,smul_eq_mul] at H
  have H := intervalIntegral.integral_mono_on h F.intervalIntegrable
    (intervalIntegrable_const (c := v)) (fun t ht ↦ (e t ht).2)
  rwa [intervalIntegral.integral_const,smul_eq_mul] at H

variable (P : Variation a b h p)

def tailTerm (x t : ℝ) := (S.answerY P).val t * h (x-t)

theorem tailTerm_int (x : ℝ) : Integrable (S.tailTerm P x) := by
  obtain ⟨K,H⟩ := (Borel.good (S.answerY P)).bdd
  exact (S.1.integrable.comp_sub_left x).bdd_mul (c := K)
    (Borel.good (S.answerY P)).meas.aestronglyMeasurable
    (ae_of_all _ fun t ↦ (Real.norm_eq_abs _).trans_le (H t))

theorem tailTerm_stencil {x : ℝ} (hx : x ∈ Icc 1 1.2) :
    (S.stencil (S.answerY P)).val x = primitive (S.tailTerm P x) 1.04 := by
  have z : ∀ t, t < b → (S.answerY P).val t = 0 :=
    fun t ht ↦ (S.answerY_ok P).off _ (fun h ↦ ht.not_ge h.1)
  let Q : Test := ⟨h,S.1.measurable,S.1.bdd⟩
  rw [S.stencil_tail z hx.1,Affine.AtZero.low_eval (f := Q) S.1.integrable,
    ← integral_sub_left_eq_self (fun y ↦ h y * (S.answerY P).val (x-y)) volume x]
  have C : (∫ t, S.tailTerm P x t) = primitive (S.tailTerm P x) 1.04 := by
    rw [primitive,intervalIntegral.integral_of_le (by norm_num : (0.16:ℝ) ≤ 1.04),
      ← integral_Icc_eq_integral_Ioc]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
    intro t ht
    unfold tailTerm
    rcases lt_or_ge t 0.16 with l|l
    · rw [z _ (by linarith only [l,(axis_bounds S.1.start).1]),zero_mul]
    have K : 1.04 < t := lt_of_not_ge (fun u ↦ ht ⟨l,u⟩)
    rw [S.1.off _ (fun e ↦ by linarith only [K,e.1,hx.2,(axis_bounds S.1.start).1]),mul_zero]
  simpa only [Q,tailTerm,sub_sub_cancel,mul_comm (h _)] using C

theorem tailTerm_step {x l r u v H : ℝ} (lr : l ≤ r) (hu : u ≤ 0) (hv : 0 ≤ v)
    (Y : ∀ t ∈ Icc l r, (S.answerY P).val t ∈ Icc u v)
    (E : ∀ t ∈ Icc l r, h (x-t) ≤ H) :
    primitive (S.tailTerm P x) r - primitive (S.tailTerm P x) l ∈
      Icc ((r-l)*(u*H)) ((r-l)*(v*H)) := by
  refine primitive_step (S.tailTerm_int P x) lr (fun t ht ↦ ?_)
  exact ⟨(mul_le_mul_of_nonpos_left (E t ht) hu).trans
    (mul_le_mul_of_nonneg_right (Y t ht).1 (S.1.nonneg _)),
    (mul_le_mul_of_nonneg_right (Y t ht).2 (S.1.nonneg _)).trans
      (mul_le_mul_of_nonneg_left (E t ht) hv)⟩

include S in
theorem h_shift_top {x t d c H : ℝ} (hx : x ≤ 1.2) (ht : d ≤ t)
    (e : 1.2-d ≤ c) (l : c ≤ 1) (u : h c ≤ H) : h (x-t) ≤ H := by
  have E : x-t ≤ c := by linarith only [hx,ht,e]
  exact (S.1.monotone (show x-t ∈ Iic 1 from E.trans l) (show c ∈ Iic 1 from l) E).trans u

theorem tailTerm_last {x : ℝ} (hx : x ∈ Icc 1 1.2)
    (prev : ∀ t ∈ Icc 1 (x-b), |(S.answerY P).val t| ≤ 9)
    (t : ℝ) (ht : t ∈ Icc 1 1.04) :
    S.tailTerm P x t ∈ Icc (-2.952) 2.952 := by
  unfold tailTerm
  by_cases e : x-t ∈ Icc b 1
  · have H := (abs_le.mp (S.h_step le_rfl e.1 e.2)).2
    rw [S.1.boundary,sub_zero] at H
    have B : h (x-t) ≤ 0.328 := by
      linarith only [H,hx.2,ht.1,(axis_bounds S.1.start).1]
    apply abs_le.mp
    rw [abs_mul,abs_of_nonneg (S.1.nonneg _)]
    exact (mul_le_mul (prev _ ⟨ht.1,by linarith only [e.1]⟩) B
      (S.1.nonneg _) (by norm_num)).trans (by norm_num)
  rw [S.1.off _ e,mul_zero]
  constructor <;> norm_num

end Ruler170.Stationary.Solution
open Ruler170.Stationary.Solution
#check @tailTerm_step
#print axioms tailTerm_stencil
#print axioms tailTerm_step
#print axioms tailTerm_last
