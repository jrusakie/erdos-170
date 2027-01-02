module

public import Ruler170.RapidEndpoint

/-! The transposed cell system reuses the already inverted rational matrix. -/

@[expose] public section
open Real MeasureTheory Set Matrix
open scoped Matrix
namespace Ruler170.Rapid.Construct
open Stationary Exact PolynomialTrial

def turn (S : Exact.System) : Exact.System := ⟨S.Mᵀ,S.Nᵀ⟩

theorem turn_M (S : Exact.System) : liftMat (turn S).M = (liftMat S.M)ᵀ := rfl

theorem turn_N (S : Exact.System) : liftMat (turn S).N = (liftMat S.N)ᵀ := rfl

def dualSystem : Exact.System := turn system

theorem dual_sample : liftMat dualSystem.M = Mesh.mat .dual Short.seed.val := by
  rw [dualSystem,turn_M,prepared.samples]
  exact Lanes.transposed.symm

theorem dual_inverse :
    liftMat dualSystem.N = (shifted a₀ (Mesh.mat .dual Short.seed.val))⁻¹ := by
  rw [dualSystem,turn_N,prepared.inv,Matrix.transpose_nonsing_inv,shifted,Matrix.transpose_add,
    Matrix.transpose_smul,Matrix.transpose_one,shifted,Lanes.transposed]
  rfl

theorem dual_invert {s : ℚ} (hs : (s:ℝ) ∈ axis) {f : Curve} {g : ℝ → ℝ}
    (L : EqOn f.val g (Icc (s:ℝ) 1)) :
    (Moving.invert s dualSystem f).val =
      (Mesh.grid hs).invert a₀ (Mesh.mat .dual Short.seed.val) g := by
  funext t
  change Curve.val (Curve.pack (Curve.strip s 1
    (Curve.scale aRef⁻¹ (f ++ Curve.scale (-1) (Moving.response s f dualSystem))))) t = _
  rw [Curve.val_pack,Curve.val_strip _ _ (Moving.le_one hs),Rat.cast_one,Cells.invert]
  by_cases e : t ∈ Icc (s:ℝ) 1
  · simp only [indicator_of_mem e,Curve.val_scale,Curve.val_add,Moving.response_val hs,
      dual_sample,dual_inverse,Moving.avg_eq hs L,L e,Rat.cast_inv,cast_a,Rat.cast_neg,
      Rat.cast_one,Pi.smul_apply,Pi.add_apply,Pi.neg_apply,Stationary.cut,
      smul_eq_mul,neg_one_mul,sub_eq_add_neg]
  simp only [indicator_of_notMem e,Pi.smul_apply,Pi.sub_apply,Stationary.cut,
    Cells.off_step _ _ _ e,sub_zero,smul_zero]

end Ruler170.Rapid.Construct
#print axioms Ruler170.Rapid.Construct.dual_inverse
#print axioms Ruler170.Rapid.Construct.dual_invert
