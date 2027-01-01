module

public import Ruler170.LaplaceCurve

/-!
# Packed minorants for the three paths used by a damped transform

The row uses an integer radius for the complex parameter. The norm
bound along the path requires nonnegative abscissae only.
-/

@[expose] public section
open Real Set
namespace Ruler170.Harmonic.Laplace
open Ruler170.Branches.Trees.Turn Ruler170.Branches.Trees.CosInt

def projCode (x y X Y : ℤ) (r : ℕ) : Panel :=
  flatPanel ((Word.scale 1000000 ((Word.scale X (slab x)).add (.scale Y (slab y)))).sub
    (.const ((|X|+|Y|)*(3200000000+6250000000000000000*(r:ℤ)^2))))

noncomputable section

structure Path (f : ℝ → ℝ) (J : ℕ → ℕ) : Prop where
  lim : ∀ j ≤ 200, J j ≤ 400
  nodes : ∀ j ≤ 200, tick (J j) = f (tick j)
  step : ∀ j < 200, |f (tick (j+1)) - f (tick j)| ≤ 1/200
  chord : ∀ a b u v : ℝ, u+v=1 → u*f a+v*f b = f (u*a+v*b)

theorem direct : Path id id :=
  ⟨fun _ h ↦ le_trans h (by decide),fun _ _ ↦ rfl,
    fun j _ ↦ by simp only [id,tick_step]; norm_num,fun _ _ _ _ _ ↦ rfl⟩

theorem reverse : Path (fun x ↦ 1-x) (fun j ↦ 200-j) := by
  refine ⟨by intros; omega,?_,?_,?_⟩
  · intro j h
    unfold tick
    rw [Nat.cast_sub h]
    push_cast
    ring
  · intro j _
    rw [sub_sub_sub_cancel_left,abs_sub_comm,tick_step]; norm_num
  intro a b u v e
  linear_combination e

theorem forward : Path (fun x ↦ 1+x) (fun j ↦ 200+j) := by
  refine ⟨by intros; omega,?_,?_,?_⟩
  · intro j _
    unfold tick
    push_cast
    ring
  · intro j _
    rw [add_sub_add_left_eq_sub,tick_step]; norm_num
  intro a b u v e
  linear_combination e

variable {b : Gaussian} {r : ℕ} {f : ℝ → ℝ} {J : ℕ → ℕ}

theorem Path.cost (p : Path f J) (hb : Allowed b) (g : ‖point b‖ ≤ (r:ℝ))
    (hr : r ≤ 200) (X Y : ℝ) :
    Cost (fun x ↦ plane X Y (damp (point b) (f x))) ((|X|+|Y|)*(r:ℝ)^2/160000) := by
  intro j hj u v hu hv e
  have a : ∀ i ≤ 200, 0 ≤ f (tick i) := by
    intro i hi
    rw [← p.nodes i hi]
    unfold tick
    positivity
  dsimp only; rw [← p.chord _ _ _ _ e]
  exact chord_projection X Y hb.real g (by exact_mod_cast hr) (a _ hj.le) (a _ hj)
    (p.step j hj) hu hv e

private theorem scale_error (X : ℝ) {a z : ℝ}
    (h : |a - (Gaussian.unit:ℝ)*z| ≤ 3200) :
    X*a - X*10^18*z ≤ |X| * 3200 := by
  have u := mul_le_mul_of_nonneg_left h (abs_nonneg X)
  rw [← abs_mul,abs_le] at u
  have eq : (Gaussian.unit:ℝ) = 10^18 := by norm_num [Gaussian.unit]
  rw [eq] at u
  linarith only [u.2]

theorem proj_minor (p : Path f J) (hb : Allowed b) (g : ‖point b‖ ≤ (r:ℝ))
    (hr : r ≤ 200) (X Y : ℤ) {x y : ℤ}
    (hx : (slab x).Rep (fun j ↦ (ray b (J j)).x))
    (hy : (slab y).Rep (fun j ↦ (ray b (J j)).y)) :
    Minor (projCode x y X Y r) (fun t ↦ plane X Y (damp (point b) (f t))) := by
  apply Minor.of_nodes (p.cost hb g hr X Y)
    ((((hx.scale X).add (hy.scale Y)).scale 1000000).sub (Word.rep_const _))
  intro j hj
  have c := ray_components hb (p.lim j hj)
  rw [p.nodes j hj] at c
  have i := scale_error (X:ℝ) c.1
  have k := scale_error (Y:ℝ) c.2
  unfold plane
  push_cast
  rw [show (S:ℝ) = 10^24 by norm_num [S]]
  linarith only [i,k]

end
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#check @proj_minor
#print axioms proj_minor
#print axioms direct
#print axioms reverse
#print axioms forward
