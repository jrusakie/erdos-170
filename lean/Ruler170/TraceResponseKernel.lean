module

public import Ruler170.TraceBoundedResult

/-! Operador de la respuesta en la orientación exacta de la comparación. -/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary.Solution
open Ruler170.Borel
variable {a b : ℝ} {h w p : ℝ → ℝ} (S : Solution a b h w)

def responseCut (b r : ℝ) (Y : Test) : Test :=
  ⟨(Icc b r).indicator Y.val,(good Y).meas.indicator measurableSet_Icc,by
    obtain ⟨C,c⟩ := (good Y).bdd
    refine ⟨C,fun x ↦ ?_⟩
    by_cases h : x ∈ Icc b r
    · rw [indicator_of_mem h]; exact c x
    rw [indicator_of_notMem h,abs_zero]
    exact (abs_nonneg _).trans (c x)⟩

theorem responseCut_at {b r x : ℝ} (Y : Test) (e : x ∈ Icc b r) :
    (responseCut b r Y).val x = Y.val x := indicator_of_mem e _

theorem responseCut_off {b r x : ℝ} (Y : Test) (e : x ∉ Icc b r) :
    (responseCut b r Y).val x = 0 := indicator_of_notMem e _

theorem responseCut_piece (b : ℝ) (Y : Test) : Piece b (responseCut b 1 Y).val :=
  ⟨(good (responseCut b 1 Y)).meas,(good (responseCut b 1 Y)).bdd,fun _ e ↦ responseCut_off Y e⟩

def stencil (Y : Test) : Test := Borel.both (signed h S.1.integrable) Y

theorem stencil_eval (Y : Test) (x : ℝ) :
    (S.stencil Y).val x =
      (∫ y, h y * Y.val (y-x)) + ∫ y, h y * Y.val (x-y) := by
  let H : Test := ⟨h,S.1.measurable,S.1.bdd⟩
  have E : (right (signed h S.1.integrable) Y).val x = ∫ y, h y * Y.val (x-y) :=
    Affine.AtZero.low_eval (f := H) S.1.integrable Y x
  change read (shift x Y) (signed h S.1.integrable) + (right _ Y).val x = _
  rw [signed_read,E]
  rfl

theorem stencil_symm {Y : Test} (u : Piece b Y.val) (x : ℝ) :
    (S.stencil Y).val x = symm Y.val h x := by
  have H := S.1.piece
  have C : Integrable (fun y ↦ Y.val y * h (x-y)) :=
    u.pair_int (H.integrable.comp_sub_left x)
  have D : Integrable (fun y ↦ Y.val y * h (x+y)) := by
    simpa only [add_comm x] using u.product H.integrable x
  rw [stencil_eval,symm]
  simp_rw [mul_add]
  rw [integral_add C D,
    ← integral_add_left_eq_self (fun y ↦ h y*Y.val (y-x)) x,
    ← integral_sub_left_eq_self (fun y ↦ h y*Y.val (x-y)) volume x]
  simp only [sub_sub_cancel,add_sub_cancel_left,mul_comm (Y.val _)]
  rw [add_comm]

/-- En x ≥ b e y ∈ [b,1], ambos y−x y x−y son ≤ r cuando x ≤ r+b.
    No se necesita regularidad en ninguno de los extremos. -/
theorem stencil_eq {Y Z : Test} {r : ℝ} (hr : 1 ≤ r)
    (e : ∀ t ≤ r, Y.val t = Z.val t) {x : ℝ} (u : x ∈ Icc b (r+b)) :
    (S.stencil Y).val x = (S.stencil Z).val x := by
  rw [stencil_eval,stencil_eval]
  congr 1
  · apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ Icc b 1
    · rw [e (y-x) (by linarith only [hy.2,u.1,S.1.start_pos,hr])]
    rw [S.1.off _ hy,zero_mul,zero_mul]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ Icc b 1
  · rw [e (x-y) (by linarith only [hy.1,u.2])]
  rw [S.1.off _ hy,zero_mul,zero_mul]

def responseStep (F Y : Test) : Test :=
  responseCut b 1.2 (a⁻¹ • (F - S.stencil Y))

theorem responseStep_at (F Y : Test) {x : ℝ} (e : x ∈ Icc b 1.2) :
    (S.responseStep F Y).val x = (F.val x - (S.stencil Y).val x) / a := by
  rw [responseStep,responseCut_at _ e,div_eq_inv_mul]
  rfl

theorem responseStep_eq {F Y Z : Test} {r : ℝ} (hr : 1 ≤ r)
    (e : ∀ t ≤ r, Y.val t = Z.val t) (x : ℝ) (hx : x ≤ r+b) :
    (S.responseStep F Y).val x = (S.responseStep F Z).val x := by
  by_cases u : x ∈ Icc b 1.2
  · rw [responseStep_at _ _ _ u,responseStep_at _ _ _ u,S.stencil_eq hr e ⟨u.1,hx⟩]
  rw [responseStep,responseStep,responseCut_off _ u,responseCut_off _ u]

end Ruler170.Stationary.Solution
open Ruler170.Stationary.Solution
#check @stencil_symm
#check @responseStep_eq
#print axioms stencil_eval
#print axioms stencil_symm
#print axioms responseStep_eq
