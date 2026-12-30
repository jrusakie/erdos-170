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

theorem transposed : mat .dual seed.val = exactMatᵀ := by
  ext i j
  change H*(seed.val (node i-node j) + seed.val (node i+node j)) =
    H*(seed.val (node i-node j) + seed.val (node j+node i))
  rw [add_comm (node i)]

theorem apply_to (W : Mat)
    (p : ∀ j, ∑ i, |(exactMat - W * shifted a₀ exactMat) i j| ≤ 0.000001)
    (q : ∀ j, ∑ i, |W i j| ≤ 1.63849) : Rows a₀ 1.6385 4.22 exactMatᵀ := by
  obtain ⟨Z,a,b⟩ := exact_witness direct W
  have E := transfer b (by simpa only [total,transpose_apply] using p)
    (by simpa only [total,transpose_apply] using q)
  refine ⟨by norm_num [a₀],by norm_num,by norm_num,by norm_num [a₀],Z,E,?_⟩
  intro i
  rw [a,sub_self]
  norm_num

theorem reverse : Rows a₀ 1.6385 4.22 (mat .dual seed.val) := by
  rw [transposed]
  exact apply_to (correction witness) (both_norms certificate samples).2 (col_norm certificate)

theorem tests : Mesh.Tests seed.val :=
  ⟨h_range,direct,reverse,fixed .primal,moving⟩

end

end Ruler170.Lanes
#print axioms Ruler170.Lanes.tests
