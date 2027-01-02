module

public import Ruler170.SplineSample
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Curvatura de una proyección compleja, también con fase desplazada. -/

@[expose] public section
open Real Set
namespace Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Borel CosInt Ruler170.Harmonic.Laplace

noncomputable section

def Spin (z : ℝ → ℂ) (w : ℂ) : Prop :=
  ∃ b : ℂ, z = (fun x : ℝ ↦ Complex.exp (w*x+b))

variable {z : ℝ → ℂ} {w : ℂ}

theorem Spin.diff (h : Spin z w) (X Y : ℝ) (c : ℂ) (x : ℝ) :
    HasDerivAt (fun y ↦ plane X Y (c*z y)) (plane X Y (c*w*z x)) x := by
  obtain ⟨b,rfl⟩ := h
  let L : ℂ := ↑X - ↑Y*Complex.I
  have pq (u : ℂ) : plane X Y u = (L*u).re := by
    simp [plane,L,Complex.mul_re,Complex.mul_im]
  have K : HasDerivAt (fun y : ℂ ↦ L*(c * Complex.exp (w*y+b)))
      (L*(c*w*Complex.exp (w*x+b))) (↑x:ℂ) := by
    convert (((((hasDerivAt_id' (↑x:ℂ)).const_mul w).add_const b).cexp).const_mul c).const_mul L using 1
    ring
  simp only [pq]
  exact K.real_of_complex

theorem Spin.first (h : Spin z w) (X Y : ℝ) :
    Twice (fun x ↦ plane X Y (z x)) (fun x ↦ plane X Y (w^2*z x)) := by
  refine ⟨fun x ↦ plane X Y (w*z x),fun x ↦ ?_,fun x ↦ ?_⟩
  · simpa only [one_mul] using h.diff X Y 1 x
  simpa only [sq] using h.diff X Y w x

theorem Spin.second (h : Spin z w) (X Y : ℝ) :
    Twice (fun x ↦ plane X Y (w^2*z x)) (fun x ↦ plane X Y ((w^2)^2*z x)) := by
  refine ⟨fun x ↦ plane X Y (w^2*w*z x),h.diff X Y (w^2),fun x ↦ ?_⟩
  rw [show (w^2)^2 = w^2*w*w by ring]
  exact h.diff X Y (w^2*w) x

theorem fourth_bound (X Y : ℝ) (c : ℂ) {u : ℂ} (a : ‖u‖ ≤ 1) :
    -((|X|+|Y|)*‖c‖^2) ≤ plane X Y (c^2*u) := by
  apply neg_le.mp
  apply (neg_le_abs _).trans ((plane_norm X Y _).trans _)
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) a)
    (add_nonneg (abs_nonneg _) (abs_nonneg _))

end
end Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Branches.Trees.Turn.Spline
#check @Spin.first
#print axioms Spin.first
#print axioms Spin.second
#print axioms fourth_bound
