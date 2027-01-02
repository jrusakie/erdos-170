module

public import Ruler170.TraceTailIntegral

/-! Dos pasos sobre la cola. Las cajas de la tabla terminan en uno. -/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary.Solution
open Ruler170.Enclose Ruler170.Borel
variable {a b : ℝ} {h w p : ℝ → ℝ} (S : Solution a b h w)

open Ruler170.Wirtinger.Trace
variable (P : Variation a b h p) {T : ℝ → ℝ} (q : TrialCore T) (D : TrialBoxes T)
include q D

theorem answerY_tail_step {x : ℝ} (hx : x ∈ Icc 1 1.2)
    (prev : ∀ t ∈ Icc 1 (x-b), |(S.answerY P).val t| ≤ 9) :
    (S.stencil (S.answerY P)).val x ∈ Icc (-2.425024) 3.236652 := by
  obtain ⟨H1,H2,H3,H4,H5⟩ := S.h_five
  have B : b₀ ≤ 0.39 := (axis_bounds centre_mem).2.trans (by norm_num)
  have C0 := S.tailTerm_step P (x := x) (l := 0.16) (r := 0.39)
    (by norm_num) (u := -6.001) (v := 0.001) (by norm_num) (by norm_num)
    (S.answerY_first P q D) (fun t _ ↦ S.h_top (x-t))
  have C1 := S.tailTerm_step P (x := x) (l := 0.39) (r := 0.5)
    (by norm_num) (u := -0.1-0.001) (v := 3+0.001) (by norm_num) (by norm_num)
    (S.answerY_box P q B (by norm_num) D.second)
    (fun t _ ↦ S.h_top (x-t))
  have C2 := S.tailTerm_step P (x := x) (l := 0.5) (r := 0.6)
    (by norm_num) (u := -0.1-0.001) (v := 4.9+0.001) (by norm_num) (by norm_num)
    (S.answerY_box P q (B.trans (by norm_num)) (by norm_num) D.third)
    (fun _ ht ↦ S.h_shift_top hx.2 ht.1 (by norm_num) (by norm_num) H1)
  have C3 := S.tailTerm_step P (x := x) (l := 0.6) (r := 0.7)
    (by norm_num) (u := -0.1-0.001) (v := 5.4+0.001) (by norm_num) (by norm_num)
    (fun t ht ↦ S.answerY_box P q (B.trans (by norm_num)) (by norm_num) D.fourth t
      ⟨ht.1,ht.2.trans (by norm_num)⟩)
    (fun _ ht ↦ S.h_shift_top hx.2 ht.1 (by norm_num) (by norm_num) H2)
  have C4 := S.tailTerm_step P (x := x) (l := 0.7) (r := 0.8)
    (by norm_num) (u := -0.1-0.001) (v := 5.4+0.001) (by norm_num) (by norm_num)
    (fun t ht ↦ S.answerY_box P q (B.trans (by norm_num)) (by norm_num) D.fourth t
      ⟨le_trans (by norm_num) ht.1,ht.2⟩)
    (fun _ ht ↦ S.h_shift_top hx.2 ht.1 (by norm_num) (by norm_num) H3)
  have C5 := S.tailTerm_step P (x := x) (l := 0.8) (r := 0.9)
    (by norm_num) (u := -0.1-0.001) (v := 4.5+0.001) (by norm_num) (by norm_num)
    (S.answerY_box P q (B.trans (by norm_num)) (by norm_num) D.fifth)
    (fun _ ht ↦ S.h_shift_top hx.2 ht.1 (by norm_num) (by norm_num) H4)
  have C6 := S.tailTerm_step P (x := x) (l := 0.9) (r := 1)
    (by norm_num) (u := -0.1-0.001) (v := 3+0.001) (by norm_num) (by norm_num)
    (S.answerY_box P q (B.trans (by norm_num)) (by norm_num) D.sixth)
    (fun _ ht ↦ S.h_shift_top hx.2 ht.1 (by norm_num) (by norm_num) H5)
  have C7 := primitive_step (S.tailTerm_int P x) (by norm_num : (1:ℝ) ≤ 1.04)
    (S.tailTerm_last P hx prev)
  have Z : primitive (S.tailTerm P x) 0.16 = 0 := intervalIntegral.integral_same
  rw [S.tailTerm_stencil P hx]
  constructor
  · linarith only [Z,C0.1,C1.1,C2.1,C3.1,C4.1,C5.1,C6.1,C7.1]
  linarith only [Z,C0.2,C1.2,C2.2,C3.2,C4.2,C5.2,C6.2,C7.2]

theorem answerY_tail_next {x : ℝ} (hx : x ∈ Icc 1 1.2)
    (prev : ∀ t ∈ Icc 1 (x-b), |(S.answerY P).val t| ≤ 9) :
    |(S.answerY P).val x| ≤ 8.93 := by
  have F := S.answer_load_bounds P hx
  have V := S.answerY_tail_step P q D hx prev
  have E := (S.answerY_ok P).eqn x ⟨(axis_one S.1.start).trans hx.1,hx.2⟩
  apply le_of_mul_le_mul_left _ S.1.atom_pos
  have A := abs_mul a ((S.answerY P).val x)
  rw [abs_of_pos S.1.atom_pos] at A
  rw [← A,abs_le]
  constructor <;> linarith only [F.1,F.2,V.1,V.2,E,(verified_residuals.narrow.toTables.narrow S).1]

theorem answerY_tail {x : ℝ} (hx : x ∈ Icc 1 1.2) : |(S.answerY P).val x| ≤ 8.93 := by
  apply S.answerY_tail_next P q D hx
  intro t ht
  have B := (axis_bounds S.1.start).1
  refine (S.answerY_tail_next P q D ⟨ht.1,by linarith only [ht.2,hx.2,B]⟩ ?_).trans (by norm_num)
  intro z hz
  exfalso
  linarith only [hz.1,hz.2,ht.2,hx.2,B]

theorem answerY_bounds : ResponseBounds b (S.answerY P) where
  left t ht := (S.answerY_ok P).off _ (fun h ↦ ht.not_ge h.1)
  early t ht := (S.answerY_first P q D t
    ⟨le_trans (by norm_num) ((axis_bounds S.1.start).1.trans ht.1),
      ht.2.trans (by norm_num)⟩).2.trans (by norm_num)
  size t ht := (S.answerY_interior P q t ht).trans (by norm_num)
  tail _ ht := (S.answerY_tail P q D ht).trans (by norm_num)

end Ruler170.Stationary.Solution
open Ruler170.Stationary.Solution
#check @answerY_bounds
#print axioms answerY_tail_step
#print axioms answerY_tail
#print axioms answerY_bounds
