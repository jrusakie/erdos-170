module

public import Ruler170.TraceSource
public import Ruler170.AffineOriented

/-!
# An exact two-step extension of the stationary adjoint

The extension suggested by notice 3-3 is implemented by iteration
on bounded Borel tests. An update uses only arguments in the previous
interval, since the primal density starts at b. No continuity at ±b
is needed and the values at these two points are retained.
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary.Solution
open Ruler170.Borel
variable {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w)

def seed : Test :=
  let v : Good w := ⟨S.2.1.meas,S.2.1.bdd⟩
  ⟨fun x ↦ w x + w (-x),v.add (v.comp measurable_neg)⟩

theorem seed_eval (x : ℝ) : S.seed.val x = w |x| := by
  change w x + w (-x) = _
  rcases le_total 0 x with e|e
  · rw [S.2.1.off (-x) (fun u ↦ by linarith only [e,u.1,S.1.start_pos]),add_zero,
      abs_of_nonneg e]
  rw [S.2.1.off x (fun u ↦ by linarith only [e,u.1,S.1.start_pos]),zero_add,
    abs_of_nonpos e]

theorem seed_integral (x : ℝ) :
    (∫ y, h y * S.seed.val (x-y)) = symm w h x := by
  have H := S.1.piece
  have W := S.2.1.piece
  have A : Integrable (fun y ↦ h y * w (x-y)) := H.pair_int (W.integrable.comp_sub_left x)
  have B : Integrable (fun y ↦ h y * w (y-x)) := by
    simpa only [sub_eq_add_neg] using H.product W.integrable (-x)
  have C : Integrable (fun y ↦ w y * h (x-y)) := W.pair_int (H.integrable.comp_sub_left x)
  have D : Integrable (fun y ↦ w y * h (x+y)) := by
    simpa only [add_comm x] using W.product H.integrable x
  change (∫ y, h y * (w (x-y) + w (-(x-y)))) = _
  unfold symm
  simp_rw [neg_sub,mul_add]
  rw [integral_add A B,integral_add C D,
    ← integral_sub_left_eq_self (fun y ↦ h y*w (x-y)) volume x,
    ← integral_add_left_eq_self (fun y ↦ h y*w (y-x)) x]
  simp only [sub_sub_cancel,add_sub_cancel_left,mul_comm (w _)]

def step (f : Test) : Test :=
  let c := right (signed h S.1.integrable) f
  let g : Good (fun x ↦ (1-c.val |x|)/a) := by
    simp only [div_eq_inv_mul]
    exact ((Good.const 1).sub ((good c).comp continuous_abs.measurable)).smul a⁻¹
  let E := {x : ℝ | |x| ∈ Icc b 1.2}
  let m : MeasurableSet E := continuous_abs.measurable measurableSet_Icc
  ⟨E.indicator (fun x ↦ (1-c.val |x|)/a),g.meas.indicator m,by
    obtain ⟨K,k⟩ := g.bdd
    refine ⟨K,fun x ↦ ?_⟩
    by_cases q : x ∈ E
    · rw [indicator_of_mem q]
      exact k x
    rw [indicator_of_notMem q,abs_zero]
    exact (abs_nonneg _).trans (k x)⟩

theorem step_eval (f : Test) (x : ℝ) :
    (S.step f).val x = if |x| ∈ Icc b 1.2 then
      (1-(∫ y, h y * f.val (|x|-y)))/a else 0 := by
  let H : Test := ⟨h,S.1.measurable,S.1.bdd⟩
  have v : (right (signed h S.1.integrable) f).val |x| = ∫ y, h y * f.val (|x|-y) :=
    Affine.AtZero.low_eval (f := H) S.1.integrable f |x|
  change {y : ℝ | |y| ∈ Icc b 1.2}.indicator
    (fun y ↦ (1-(right (signed h S.1.integrable) f).val |y|)/a) x = _
  by_cases e : |x| ∈ Icc b 1.2
  · rw [ite_eq_left e,← v,
      indicator_of_mem (show x ∈ {x : ℝ | |x| ∈ Icc b 1.2} from e)]
  rw [ite_eq_right e,indicator_of_notMem (show x ∉ {x : ℝ | |x| ∈ Icc b 1.2} from e)]

theorem first_agrees (x : ℝ) (hx : |x| ≤ 1) :
    (S.step S.seed).val x = S.seed.val x := by
  rw [step_eval,seed_eval,seed_integral]
  by_cases l : b ≤ |x|
  · rw [ite_eq_left (show |x| ∈ Icc b 1.2 from ⟨l,hx.trans (by norm_num)⟩),
      div_eq_iff S.1.atom_pos.ne']
    have A : a*w |x| + symm w h |x| = 1 := S.2.1.eqn _ ⟨l,hx⟩
    linarith only [A]
  rw [ite_eq_right (fun e ↦ l e.1),S.2.1.off |x| (fun e ↦ l e.1)]

theorem widen {f g : Test} {r : ℝ} (hr : 1 ≤ r)
    (e : ∀ t : ℝ, |t| ≤ r → f.val t = g.val t) (x : ℝ) (hx : |x| ≤ r+b) :
    (S.step f).val x = (S.step g).val x := by
  have E : (∫ y, h y * f.val (|x|-y)) = ∫ y, h y * g.val (|x|-y) := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ Icc b 1
    · rw [e (|x|-y) (abs_le.mpr ⟨by linarith only [abs_nonneg x,hy.2,hr],
        by linarith only [hx,hy.1]⟩)]
    rw [S.1.off _ hy,zero_mul,zero_mul]
  rw [step_eval,step_eval,E]

def extension : Test := S.step (S.step S.seed)

theorem extension_even (x : ℝ) : S.extension.val (-x) = S.extension.val x := by
  rw [extension,step_eval,step_eval,abs_neg]

theorem extension_off (x : ℝ) (e : |x| ∉ Icc b 1.2) : S.extension.val x = 0 := by
  rw [extension,step_eval,ite_eq_right e]

theorem extension_left (x : ℝ) (e : |x| < b) : S.extension.val x = 0 :=
  S.extension_off x (fun h ↦ e.not_ge h.1)

theorem extension_agrees (x : ℝ) (e : |x| ≤ 1) : S.extension.val x = w |x| :=
  (S.widen le_rfl S.first_agrees x (le_add_of_le_of_nonneg e S.1.start_pos.le)).trans
    ((S.first_agrees x e).trans (S.seed_eval x))

theorem extension_recurrence (x : ℝ) (e : x ∈ Icc b 1.2) :
    a*S.extension.val x + (∫ y, h y * S.extension.val (x-y)) = 1 := by
  have l := S.1.start_pos.le
  have p := abs_of_nonneg (l.trans e.1)
  have m : |x| ≤ 1+b+b := by rw [p]; linarith only [e.2,(axis_bounds S.1.start).1]
  have F : (S.step S.extension).val x = S.extension.val x :=
    S.widen (le_add_of_nonneg_right l) (S.widen le_rfl S.first_agrees) x m
  rw [step_eval,p,ite_eq_left e,div_eq_iff S.1.atom_pos.ne'] at F
  linarith only [F]

end Ruler170.Stationary.Solution
open Ruler170.Stationary.Solution
#check @extension_recurrence
#print axioms seed_integral
#print axioms extension_even
#print axioms extension_left
#print axioms extension_agrees
#print axioms extension_recurrence
