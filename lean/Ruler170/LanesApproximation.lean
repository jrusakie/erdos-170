module

public import Ruler170.LanesSamples

/-!
# Rounding error on the actual matrix of the initial profile
-/

@[expose] public section
open Finset
namespace Ruler170.Lanes

open Ruler170.Exact Ruler170.Exact.Short Ruler170.Stationary Ruler170.Enclose Set

open Matrix Ruler170.Stationary.Mesh
noncomputable section

abbrev Mat := Matrix Idx Idx ℝ

def exactMat := mat .primal seed.val
def approx (d : Data) : Mat := Matrix.of fun i j ↦ (d.digitM i.val j.val:ℝ)
def correction (u : Vec) : Mat := Matrix.of fun i j ↦
  ((digit (atIndex u i.val).1 j.val:ℝ) - digit (atIndex u i.val).2 j.val) / S

variable {d : Data} (a : Samples d)
include a

theorem errplus (i j : Idx) :
    |(S:ℝ)*(H*seed.val (node i+node j)) - digit d.p (i.val+j.val)| ≤ 32 := by
  have E := distance (a.plus (i.val+j.val) (by omega))
  rw [pointP] at E
  have P : node i+node j = 2*b₀ + (((i.val+j.val:ℕ):ℝ)+1)*H := by
    rw [plus_eq,Nat.cast_add]
    ring
  rwa [P]

theorem errminus (i j : Idx) :
    |(S:ℝ)*(H*seed.val (node j-node i)) -
      ((if i.val ≤ j.val then digit d.q (j.val-i.val) else 0 : ℕ):ℝ)| ≤ 32 := by
  split
  · next h =>
    have E := distance (a.minus (j.val-i.val) (by omega))
    rw [pointQ] at E
    have P : node j-node i = ((j.val-i.val:ℕ):ℝ)*H := by
      unfold node Mesh.left H
      rw [Nat.cast_sub h]
      ring
    rwa [P]
  · next h =>
    have e : (j.val:ℝ) < i.val := by exact_mod_cast (lt_of_not_ge h)
    have c := mul_le_mul_of_nonneg_right e.le H_pos
    have p : node j-node i < b₀ := by
      unfold node Mesh.left
      unfold H at c
      linarith only [c,b_lo]
    rw [h_piece.off _ (fun hx ↦ p.not_ge hx.1)]
    norm_num

omit a in
theorem primal_apply (h : ℝ → ℝ) (i j : Idx) :
    mat .primal h i j = H*(h (node j-node i)+h (node i+node j)) := rfl

theorem approx_error (i j : Idx) :
    |(S:ℝ)*exactMat i j - approx d i j| ≤ 64 := by
  have A := errplus a i j
  have B := errminus a i j
  rw [exactMat,primal_apply,approx,Matrix.of_apply,Data.digitM,Nat.cast_add,
    add_comm (digit d.p _ : ℝ),mul_add,mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add B A).trans (by norm_num))

end

end Ruler170.Lanes
#print axioms Ruler170.Lanes.approx_error
