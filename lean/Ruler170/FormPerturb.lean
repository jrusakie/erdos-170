module

public import Ruler170.FormSpatial

/-!
# Control of the two rank one errors

Both pairs of axes are orthonormal before projection. The estimates
compare in square integral on the line, so moving a jump is allowed.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares

variable {f g h : ℝ → ℝ} {a : ℝ}

theorem close_ray (p : Signal g) (q : Signal h) (u : dot g g = 1) (v : dot h h = 1)
    (b : 0 ≤ a) (e : Spectral.weight (g-h) ≤ a^2) (t : Signal f) :
    |dot g f ^ 2 - dot h f ^ 2| ≤ 2*a*Spectral.weight f := by
  have C {l : ℝ → ℝ} (s : Signal l) (d : dot l l = 1) : |dot l f| ≤ √(Spectral.weight f) := by
    have z := schwarz s t
    rw [← square l,d,one_mul] at z
    simpa only [sqrt_sq_eq_abs] using sqrt_le_sqrt z
  have E := (schwarz (p.sub q) t).trans (mul_le_mul_of_nonneg_right e (nonnegative f))
  rw [symm,dot_sub t p q,symm f g,symm f h] at E
  have D := sqrt_le_sqrt E
  rw [sqrt_sq_eq_abs,sqrt_mul (sq_nonneg _),sqrt_sq b] at D
  rw [sq_sub_sq,abs_mul]
  have F := (abs_add_le ..).trans (add_le_add (C p u) (C q v))
  refine (mul_le_mul F D (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [show ∀ x : ℝ, (x+x)*(a*x) = 2*a*x^2 by intro x; ring,sq_sqrt (nonnegative f)]

def Nearby (A B : Axes) : Prop :=
  Spectral.weight (A.u-B.u) ≤ (1e-11)^2 ∧ Spectral.weight (A.v-B.v) ≤ (1e-11)^2

theorem close_axes {A B : Axes} (p : Nearby A B) (t : Signal f) :
    |(remove A).form f - (remove B).form f| ≤ 2.5e-11 * Spectral.weight f := by
  have l := abs_le.mp (close_ray A.one B.one A.uu B.uu (by norm_num) p.1 t)
  have r := abs_le.mp (close_ray A.two B.two A.vv B.vv (by norm_num) p.2 t)
  rw [remove_form _ t,remove_form _ t]
  exact abs_le.mpr ⟨by linarith only [l.1,r.1],by linarith only [l.2,r.2]⟩

theorem replacement {c : Recipe} (u : c.Regular) {A : Axes} {C : Kernel} {r : ℝ}
    (p : Nearby c.axes A) (e : distance (u.spatial a r) C ≤ (5e-11)^2) (t : Frame f) :
    (combined A kernelB.operator C.operator a (diagonalTerm a)).form f -
      1e-10 * Spectral.weight f ≤ c.value a r f := by
  have E := (abs_le.mp (perturb t (by norm_num) e)).1
  have H := (abs_le.mp (close_axes p t.signal)).2
  rw [exact_form u t,Action.form,expand _ _ _ _ _ t t.signal,square]
  unfold Action.form at E H ⊢
  linarith only [E,H,nonnegative f]

end Ruler170.Forms
#print axioms Ruler170.Forms.replacement
