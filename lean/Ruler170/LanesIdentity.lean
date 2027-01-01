module

public import Ruler170.LanesRounding

/-!
# An exact witness for the transpose from one approximate product
-/

@[expose] public section
open Finset
namespace Ruler170.Lanes

open Ruler170.Exact Ruler170.Exact.Short Ruler170.Stationary Ruler170.Enclose Set

open Matrix Ruler170.Stationary.Mesh
noncomputable section

open scoped Matrix

variable {M : Mat}

theorem right_matrix (p : Rows a₀ 2.769 6.02 M) :
    ∃ C : Mat, shifted a₀ M * C = 1 := by
  choose v hv using fun j : Idx ↦ p.solve (fun i ↦ (1:Mat) i j)
  refine ⟨Matrix.of fun i j ↦ v j i,?_⟩
  ext i j
  exact congrFun (hv j) i

theorem flip_shift (M : Mat) : (shifted a₀ M)ᵀ = shifted a₀ Mᵀ := by
  rw [shifted,transpose_add,transpose_smul,transpose_one,shifted]

theorem exact_witness (p : Rows a₀ 2.769 6.02 M) (W : Mat) :
    ∃ Z : Mat, Z * shifted a₀ Mᵀ = Mᵀ ∧
      (1-Z) * (M-W*shifted a₀ M)ᵀ = a₀ • (Z - Wᵀ) := by
  obtain ⟨C,c⟩ := right_matrix p
  let Y := a₀ • Cᵀ
  have E : Y * shifted a₀ Mᵀ = a₀ • (1:Mat) := by
    rw [← flip_shift,← transpose_one (α:=ℝ) (n:=Idx)]
    unfold Y
    rw [Matrix.smul_mul,← transpose_mul,c]
  have V : (1-Y) * shifted a₀ Mᵀ = Mᵀ := by
    rw [Matrix.sub_mul,one_mul,E,shifted,add_sub_cancel_left]
  refine ⟨1-Y,V,?_⟩
  rw [sub_sub_cancel,transpose_sub,transpose_mul,flip_shift,Matrix.mul_sub,
    ← Matrix.mul_assoc,E,Matrix.smul_mul,Matrix.smul_mul,one_mul,smul_sub]
  congr 1
  rw [shifted,Matrix.mul_add,Matrix.mul_smul,mul_one] at E
  rw [smul_sub,← Matrix.smul_mul]
  exact eq_sub_of_add_eq' E

end

end Ruler170.Lanes
#print axioms Ruler170.Lanes.exact_witness
