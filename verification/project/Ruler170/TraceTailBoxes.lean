module

public import Ruler170.TraceTailLoad

/-! Seis cajas interiores transferidas al soporte móvil y cotas de h sin datos nuevos. -/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary.Solution
open Ruler170.Enclose Ruler170.Borel
variable {a b : ℝ} {h w p : ℝ → ℝ} (S : Solution a b h w)

/-- Las cinco últimas cotas inferiores pueden ser la misma. -/
structure TrialBoxes (T : ℝ → ℝ) : Prop where
  first  : ∀ t ∈ Icc b₀ 0.39, T t ∈ Icc (-6) 0
  second : ∀ t ∈ Icc 0.39 0.5, T t ∈ Icc (-0.1) 3
  third  : ∀ t ∈ Icc 0.5 0.6, T t ∈ Icc (-0.1) 4.9
  fourth : ∀ t ∈ Icc 0.6 0.8, T t ∈ Icc (-0.1) 5.4
  fifth  : ∀ t ∈ Icc 0.8 0.9, T t ∈ Icc (-0.1) 4.5
  sixth  : ∀ t ∈ Icc 0.9 1, T t ∈ Icc (-0.1) 3

theorem TrialBoxes.height {T : ℝ → ℝ} (D : TrialBoxes T) (E : Piece b₀ T) (t : ℝ) :
    |T t| ≤ 6 := by
  by_cases e : t ∈ Icc b₀ 1
  · rw [abs_le]
    rcases le_total t 0.39 with h₁|h₁
    · exact ⟨(D.first t ⟨e.1,h₁⟩).1,(D.first t ⟨e.1,h₁⟩).2.trans (by norm_num)⟩
    rcases le_total t 0.5 with h₂|h₂
    · have R := D.second t ⟨h₁,h₂⟩
      exact ⟨le_trans (by norm_num) R.1,R.2.trans (by norm_num)⟩
    rcases le_total t 0.6 with h₃|h₃
    · have R := D.third t ⟨h₂,h₃⟩
      exact ⟨le_trans (by norm_num) R.1,R.2.trans (by norm_num)⟩
    rcases le_total t 0.8 with h₄|h₄
    · have R := D.fourth t ⟨h₃,h₄⟩
      exact ⟨le_trans (by norm_num) R.1,R.2.trans (by norm_num)⟩
    rcases le_total t 0.9 with h₅|h₅
    · have R := D.fifth t ⟨h₄,h₅⟩
      exact ⟨le_trans (by norm_num) R.1,R.2.trans (by norm_num)⟩
    have R := D.sixth t ⟨h₅,e.2⟩
    exact ⟨le_trans (by norm_num) R.1,R.2.trans (by norm_num)⟩
  rw [E.off t e,abs_zero]
  norm_num

include S

theorem h_model_top {x : ℝ} (e : x ∈ Icc 0 1) : h x ≤ model x + 0.000441 := by
  have E := verified_residuals.narrow.toTables.poly x e
  linarith only [(abs_le.mp (S.primal_close x)).2,(abs_le.mp E).2]

theorem h_five :
    h 0.7 ≤ 1.52 ∧ h 0.6 ≤ 1.36 ∧ h 0.5 ≤ 1.12 ∧ h 0.4 ≤ 0.81 ∧ h 0.3 ≤ 0.47 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply (S.h_model_top (by constructor <;> norm_num)).trans <;>
    norm_num [model,quintic]

variable (P : Variation a b h p) {T : ℝ → ℝ} (q : TrialCore T)
include P q

theorem answerY_box {l r u v : ℝ} (hl : b₀ ≤ l) (hr : r ≤ 1)
    (e : ∀ t ∈ Icc l r, T t ∈ Icc u v) (t : ℝ) (ht : t ∈ Icc l r) :
    (S.answerY P).val t ∈ Icc (u-0.001) (v+0.001) := by
  have B := (sub_pos.mp (verified_residuals.narrow.toTables.arc.locate S).2.2.1).le
  have H := S.answerY_close P q t ⟨B.trans (hl.trans ht.1),ht.2.trans hr⟩
  rw [max_eq_right (hl.trans ht.1)] at H
  constructor <;> linarith only [abs_le.mp H,(e t ht).1,(e t ht).2]

theorem answerY_first (D : TrialBoxes T) (t : ℝ) (ht : t ∈ Icc 0.16 0.39) :
    (S.answerY P).val t ∈ Icc (-6.001) 0.001 := by
  rcases lt_or_ge t b with e|e
  · rw [(S.answerY_ok P).off _ (fun h ↦ e.not_ge h.1)]
    constructor <;> norm_num
  have H := S.answerY_close P q t ⟨e,ht.2.trans (by norm_num)⟩
  have E := D.first (max b₀ t) ⟨le_max_left ..,max_le
    ((axis_bounds centre_mem).2.trans (by norm_num)) ht.2⟩
  constructor <;> linarith only [abs_le.mp H,E.1,E.2]

theorem answerY_interior (t : ℝ) (ht : t ∈ Icc b 1) :
    |(S.answerY P).val t| ≤ 6.001 := by
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (S.answerY_close P q t ht),
    abs_le.mp (q.height (max b₀ t))]

end Ruler170.Stationary.Solution
open Ruler170.Stationary.Solution
#check @answerY_box
#print axioms TrialBoxes.height
#print axioms h_five
#print axioms answerY_first
#print axioms answerY_interior
