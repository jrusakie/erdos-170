module

public import Ruler170.TraceResponseExact

/-! Propagación unilateral del error de la respuesta en la cola. -/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary.Solution
open Ruler170.Enclose Ruler170.Borel
variable {a b : ℝ} {h w p : ℝ → ℝ} (S : Solution a b h w)

variable {F Y Z : Test}

theorem stencil_tail (hz : ∀ t, t < b → Z.val t = 0) {x : ℝ} (hx : 1 ≤ x) :
    (S.stencil Z).val x = (right (signed h S.1.integrable) Z).val x := by
  change read (shift x Z) _ + _ = _
  rw [signed_read]
  suffices E : (∫ y, h y * (shift x Z).val y) = 0 by rw [E,zero_add]
  apply integral_eq_zero_of_ae
  filter_upwards with y
  change h y * Z.val (y-x) = 0
  by_cases u : y ∈ Icc b 1
  · rw [hz _ (by linarith only [hx,u.2,S.1.start_pos]),mul_zero]
  rw [S.1.off _ u,zero_mul]

theorem stencil_lipschitz (hy : ∀ t, t < b → Y.val t = 0)
    (hz : ∀ t, t < b → Z.val t = 0) {R r : ℝ} (R0 : 0 ≤ R)
    (e : ∀ t ∈ Icc b r, |Y.val t - Z.val t| ≤ R) {x : ℝ} (hx : x ∈ Icc 1 (r+b)) :
    |(S.stencil Y).val x - (S.stencil Z).val x| ≤ 0.935 * R := by
  rw [S.stencil_tail hy hx.1,S.stencil_tail hz hx.1]
  change |read (shift x (rev Y)) _ - read (shift x (rev Z)) _| ≤ _
  rw [← read_sub,signed_read,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (S.1.integrable.mul_const R)
    (ae_of_all _ fun y ↦ ?_)).trans ?_
  · change ‖h y * (Y.val (-(y-x)) - Z.val (-(y-x)))‖ ≤ h y * R
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (S.1.nonneg _),neg_sub]
    by_cases u : y ∈ Icc b 1
    · refine mul_le_mul_of_nonneg_left ?_ (S.1.nonneg _)
      rcases lt_or_ge (x-y) b with l|l
      · rw [hy _ l,hz _ l,sub_zero,abs_zero]
        exact R0
      exact e _ ⟨l,by linarith only [hx.2,u.1]⟩
    rw [S.1.off _ u,zero_mul,zero_mul]
  rw [integral_mul_const]
  refine mul_le_mul_of_nonneg_right ?_ R0
  have H := (abs_le.mp (verified_residuals.narrow.toTables.arc.locate S).2.2.2.2.le).2
  unfold centre mass at H
  linarith only [H,(verified_residuals.narrow.toTables.narrow S).1]

theorem tail_step (d : S.Responds F Y) (hz : ∀ t, t < b → Z.val t = 0)
    {R δ r : ℝ} (R0 : 0 ≤ R) (δ0 : 0 ≤ δ) (hr : 1 ≤ r)
    (e : ∀ t ∈ Icc b r, |Y.val t - Z.val t| ≤ R)
    (res : ∀ t ∈ Icc 1 1.2, |a*Z.val t + (S.stencil Z).val t - F.val t| ≤ δ)
    (x : ℝ) (hx : x ∈ Icc b (min 1.2 (r+b))) :
    |Y.val x - Z.val x| ≤ 1.5*R + 1.6*δ := by
  rcases le_or_gt x 1 with q|q
  · exact (e x ⟨hx.1,q.trans hr⟩).trans (by linarith only [R0,δ0])
  obtain ⟨l,u⟩ := le_min_iff.mp hx.2
  have D := S.stencil_lipschitz (fun t ht ↦ d.off _ (fun g ↦ ht.not_ge g.1)) hz R0 e
    (x := x) ⟨q.le,u⟩
  have E := d.eqn x ⟨hx.1,l⟩
  have T := res x ⟨q.le,l⟩
  have B : a*|Y.val x - Z.val x| ≤ 0.935*R + δ := by
    rw [← abs_of_nonneg S.1.atom_pos.le,← abs_mul,abs_le,mul_sub]
    constructor <;> linarith only [E,abs_le.mp D,abs_le.mp T]
  have C := mul_le_mul_of_nonneg_right (verified_residuals.narrow.toTables.narrow S).1
    (abs_nonneg (Y.val x - Z.val x))
  linarith only [C,B,R0,δ0]

theorem tail_stability (d : S.Responds F Y) (hz : ∀ t, t < b → Z.val t = 0)
    {R δ : ℝ} (R0 : 0 ≤ R) (δ0 : 0 ≤ δ)
    (e : ∀ t ∈ Icc b 1, |Y.val t - Z.val t| ≤ R)
    (res : ∀ t ∈ Icc 1 1.2, |a*Z.val t + (S.stencil Z).val t - F.val t| ≤ δ)
    (x : ℝ) (hx : x ∈ Icc b 1.2) : |Y.val x - Z.val x| ≤ 2.25*R + 4*δ := by
  have y := S.tail_step d hz R0 δ0 le_rfl e res
  have r : 1 ≤ min 1.2 (1+b) :=
    le_min (by norm_num) (le_add_of_nonneg_right S.1.start_pos.le)
  have last : x ≤ min 1.2 (min 1.2 (1+b) + b) := by
    rw [← min_add_add_right]
    exact le_min hx.2 (le_min (by linarith only [hx.2,S.1.start_pos])
      (by linarith only [hx.2,(axis_bounds S.1.start).1]))
  have z := S.tail_step d hz (by positivity) δ0 r y res x ⟨hx.1,last⟩
  linarith only [z]

end Ruler170.Stationary.Solution
open Ruler170.Stationary.Solution
#check @tail_stability
#print axioms stencil_lipschitz
#print axioms tail_stability
