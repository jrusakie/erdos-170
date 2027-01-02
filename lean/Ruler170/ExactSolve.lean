module

public import Ruler170.ExactMesh
public import Ruler170.Terms

/-!
# Rational version of the augmented linear solve

We need the right hand side only on the closed interval. In particular
a jump starting at the left endpoint can replace a constant on the line.
-/

@[expose] public section
open MeasureTheory Set Matrix Finset

namespace Ruler170.Exact
open PolynomialTrial Stationary Stationary.Mesh Elimination

structure Item where
  x : ℚ
  f : Curve

def Item.Matches (u : Item) (z : Series.Pair) : Prop :=
  (u.x:ℝ) = z.1 ∧ u.f.val = z.2 ∧ u.f.Balanced

namespace Moving

def base (s : ℚ) (h : Curve) : Curve :=
  Curve.pack (Curve.strip s 1 (Curve.after ⟨bRef,true⟩ h))

def invert (s : ℚ) (S : System) (f : Curve) : Curve :=
  let v := response s f S
  Curve.pack (Curve.strip s 1 (Curve.scale aRef⁻¹ (f ++ Curve.scale (-1) v)))

def direction (s : ℚ) (S : System) (h : Curve) : Curve :=
  invert s S (Curve.scale (-1) (base s h))

def solve (s : ℚ) (S : System) (p : Curve) (z : ℚ) (f : Curve) : Item :=
  let u := invert s S f
  let x := (z-u.sample s) / p.sample s
  ⟨x,Curve.pack (u ++ Curve.scale x p)⟩

theorem balanced_base (s : ℚ) (h : Curve) : (base s h).Balanced :=
  (Curve.balanced_strip _ _ _).pack

theorem balanced_invert (s : ℚ) (S : System) (f : Curve) : (invert s S f).Balanced :=
  (Curve.balanced_strip _ _ _).pack

variable {s : ℚ} (hs : (s:ℝ) ∈ axis)
    {h : Curve} {S : System} (ok : S.Correct h)

include hs

theorem le_one : s ≤ 1 := by
  have E := (axis_bounds hs).2
  have H : (s:ℝ) ≤ 1 := by linarith
  exact_mod_cast H

theorem val_base (h : Curve) : (base s h).val = padded s h.val 0 := by
  funext t
  rw [base,Curve.val_pack,Curve.val_strip _ _ (le_one hs),Rat.cast_one,padded,Stationary.cut]
  by_cases u : t ∈ Icc (s:ℝ) 1
  · rw [indicator_of_mem u,indicator_of_mem u,Curve.val_after]
    by_cases v : t < b₀ <;> simp [Cut.onR,cast_b,v,not_le,le_of_not_gt]
  rw [indicator_of_notMem u,indicator_of_notMem u]

theorem avg_eq {f g : ℝ → ℝ} (L : EqOn f g (Icc (s:ℝ) 1)) :
    (grid hs).avg f = (grid hs).avg g := by
  funext i
  rw [Cells.avg,Cells.avg]
  exact congrArg (· / _) (setIntegral_congr_fun ((grid hs).bSet i)
    (fun _ hx ↦ L ((grid hs).sub _ hx)))

include ok

theorem val_invert {f : Curve} {g : ℝ → ℝ}
    (L : EqOn f.val g (Icc (s:ℝ) 1)) :
    (invert s S f).val = (grid hs).invert a₀ (Mesh.mat .primal h.val) g := by
  funext t
  change Curve.val (Curve.pack (Curve.strip s 1
    (Curve.scale aRef⁻¹ (f ++ Curve.scale (-1) (response s f S))))) t = _
  rw [Curve.val_pack,Curve.val_strip _ _ (le_one hs),Rat.cast_one,Cells.invert]
  by_cases e : t ∈ Icc (s:ℝ) 1
  · simp only [indicator_of_mem e,Curve.val_scale,Curve.val_add,response_val hs,
      ok.samples,ok.inv,avg_eq hs L,L e,Rat.cast_inv,cast_a,Rat.cast_neg,Rat.cast_one,
      Pi.smul_apply,Pi.add_apply,Pi.neg_apply,Stationary.cut,smul_eq_mul,neg_one_mul,sub_eq_add_neg]
  simp only [indicator_of_notMem e,Pi.smul_apply,Pi.sub_apply,Stationary.cut,
    Cells.off_step _ _ _ e,sub_zero,smul_zero]

theorem val_direction :
    (direction s S h).val =
      (grid hs).invert a₀ (Mesh.mat .primal h.val) (fun t ↦ -padded s h.val 0 t) := by
  apply val_invert hs ok
  intro t _
  rw [Curve.val_scale,val_base hs,Rat.cast_neg,Rat.cast_one,neg_one_mul]

theorem solve_eq {z : ℚ} {f : Curve} {Y : Series.Pair} (u : (z:ℝ) = Y.1)
    (e : EqOn f.val Y.2 (Icc (s:ℝ) 1)) :
    (solve s S (direction s S h) z f).Matches (Series.solve hs h.val Y) := by
  have b := balanced_invert s S f
  have c : (direction s S h).Balanced := balanced_invert _ _ _
  unfold solve Series.solve
  dsimp only [Item.Matches]
  refine ⟨?_,?_,(b.add (c.scale _)).pack⟩
  · rw [Rat.cast_div,Rat.cast_sub,u,Curve.val_sample,Curve.val_sample,
      val_invert hs ok e,val_direction hs ok]
  funext t
  rw [Curve.val_pack,Curve.val_add,Curve.val_scale,Rat.cast_div,Rat.cast_sub,u,
    Curve.val_sample,Curve.val_sample,val_invert hs ok e,val_direction hs ok]
  rfl

end Moving
end Ruler170.Exact

#print axioms Ruler170.Exact.Moving.solve_eq
