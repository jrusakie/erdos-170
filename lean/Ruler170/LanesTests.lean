module

public import Ruler170.LanesTransfer
public import Ruler170.LanesChecked
public import Ruler170.LanesMeasure
public import Ruler170.OperatorBound

/-!
# Both sample inverses and all oscillations of the fixed trial
-/

@[expose] public section
open Finset
namespace Ruler170.Lanes

open Ruler170.Exact Ruler170.Exact.Short Ruler170.Stationary Ruler170.Enclose Set

open Matrix Ruler170.Stationary.Mesh
noncomputable section

open scoped Matrix

theorem direct : Rows a₀ 2.769 6.02 exactMat := by
  refine ⟨by norm_num [a₀],by norm_num,by norm_num,by norm_num [a₀],correction witness,
    fun i ↦ (row_norm certificate i).trans (by norm_num),(both_norms certificate samples).1⟩

theorem dual_transpose (h : ℝ → ℝ) : mat .dual h = (mat .primal h)ᵀ := by
  ext i j
  change H*(h (node i-node j) + h (node i+node j)) =
    H*(h (node i-node j) + h (node j+node i))
  rw [add_comm (node i)]

theorem transposed : mat .dual seed.val = exactMatᵀ := dual_transpose _

theorem apply_to {M : Mat} (r : Rows a₀ 2.769 6.02 M) (W : Mat)
    (p : ∀ j, ∑ i, |(M - W * shifted a₀ M) i j| ≤ 0.000001)
    (q : ∀ j, ∑ i, |W i j| ≤ 1.63849) : Rows a₀ 1.6385 4.22 Mᵀ := by
  obtain ⟨Z,a,b⟩ := exact_witness r W
  have E := transfer b (by simpa only [total,transpose_apply] using p)
    (by simpa only [total,transpose_apply] using q)
  refine ⟨by norm_num [a₀],by norm_num,by norm_num,by norm_num [a₀],Z,E,?_⟩
  intro i
  rw [a,sub_self]
  norm_num

theorem reverse : Rows a₀ 1.6385 4.22 (mat .dual seed.val) := by
  rw [transposed]
  exact apply_to direct (correction witness) (both_norms certificate samples).2
    (col_norm certificate)

theorem tests : Mesh.Tests seed.val :=
  ⟨h_range,direct,reverse,fixed .primal,moving⟩

end

end Ruler170.Lanes
#print axioms Ruler170.Lanes.tests
