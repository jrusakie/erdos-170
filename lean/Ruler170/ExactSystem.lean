module

public import Ruler170.ExactElimination
public import Ruler170.ExactPair
public import Ruler170.TrialMesh
public import Ruler170.RationalInverse

/-!
# Preparing a fixed rational system

The 400 by 400 matrix uses the fixed sampling points even when the cells
for the means are moved. It is constructed once per initial spline.
The inverse is obtained by the finite updates of ExactElimination.
-/

@[expose] public section
open Matrix Finset

namespace Ruler170.Exact
open PolynomialTrial Stationary Stationary.Mesh Elimination

abbrev Mat := Sq 400
abbrev Values := Vec 400

noncomputable def liftVec (v : Values) (i : Idx) : ℝ := v i
noncomputable def liftMat (M : Mat) : Matrix Idx Idx ℝ := of fun i j ↦ (M i j:ℝ)

theorem lift_action (M : Mat) (v : Values) :
    liftVec (M *ᵥ v) = liftMat M *ᵥ liftVec v := by
  funext i
  simp only [liftVec,liftMat,of_apply,mulVec,dotProduct,Rat.cast_sum,Rat.cast_mul]

theorem lift_product (M N : Mat) :
    liftMat (M*N) = liftMat M * liftMat N := by
  ext i j
  simp only [liftMat,of_apply,Matrix.mul_apply,Rat.cast_sum,Rat.cast_mul]

theorem lift_inv (M : Mat) (ok : IsUnit (liftMat M)) :
    liftMat (inverse M) = (liftMat M)⁻¹ := by
  have inj : Function.Injective M.mulVec := by
    intro x y he
    have e : liftVec x = liftVec y := by
      apply mulVec_injective_iff_isUnit.mpr ok
      rw [← lift_action,← lift_action,he]
    exact funext fun i ↦ Rat.cast_injective (congrFun e i : (x i:ℝ) = y i)
  have L := congrArg liftMat (exact_inverse M inj)
  have I : liftMat 1 = 1 := by
    ext i j
    by_cases h : i = j <;> simp [liftMat,Matrix.one_apply,h]
  rw [lift_product,I] at L
  have H := congrArg (· * (liftMat M)⁻¹) L
  rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp ok),mul_one,one_mul] at H
  exact H

structure System where
  M : Mat
  N : Mat

namespace System

def matrix (h : Curve) : Mat :=
  Matrix.of fun i j ↦ dxQ * (h.sample (nodeQ j-nodeQ i) + h.sample (nodeQ i+nodeQ j))

def shift (M : Mat) : Mat := Matrix.of (pert (fun i j ↦ M i j) aRef)

def prepare (h : Curve) : System :=
  tabMatrix (matrix h) fun M ↦ ⟨M, inverse (shift M)⟩

structure Correct (S : System) (h : Curve) : Prop where
  samples : liftMat S.M = mat .primal (Curve.val h)
  inv : liftMat S.N = (shifted a₀ (mat .primal (Curve.val h)))⁻¹

theorem samples (h : Curve) : liftMat (matrix h) = mat .primal (Curve.val h) := by
  ext i j
  simp only [liftMat,matrix,of_apply,Rat.cast_mul,Rat.cast_add,Curve.val_sample,
    Rat.cast_sub,cast_dx,cast_node,mat,Mesh.sample,kernel,diff]

theorem cast_shift (M : Mat) : liftMat (shift M) = shifted a₀ (liftMat M) := by
  ext i j
  rw [← cast_a]
  exact (shift_entry (fun i j ↦ M i j) aRef i j).symm

theorem correct {h : Curve} (T : Mesh.Tests (Curve.val h)) : (prepare h).Correct h := by
  have ok : IsUnit (liftMat (shift (matrix h))) := by
    rw [cast_shift,samples]
    exact mulVec_surjective_iff_isUnit.mp T.primal.solve
  rw [prepare,tabMatrix_eq]
  refine ⟨samples h,?_⟩
  exact (lift_inv _ ok).trans (by rw [cast_shift,samples])

end System
end Ruler170.Exact
#print axioms Ruler170.Exact.System.correct
