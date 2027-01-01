module

public import Ruler170.EncloseCancel

/-!
# Exactly two charges suffice for the jump, even for the moving endpoint
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

noncomputable section

open Finset
open Ruler170.Stationary.Mesh

def column (i : Idx) (k : ℕ) : Idx := ⟨min 399 (k-(i.val+1)),by omega⟩
def toll (i j : Idx) (k : ℕ) : ℝ := if j = column i k then 1.596 else 0
def both (i j : Idx) := toll i j 323 + toll i j 324

theorem toll_nonneg (i j : Idx) (k : ℕ) : 0 ≤ toll i j k := by
  unfold toll
  split <;> norm_num

theorem toll_eq {i j : Idx} {k : ℕ} (a : i.val+j.val+1 = k) : toll i j k = 1.596 := by
  have E : j = column i k := by
    apply Fin.ext
    unfold column
    simp only
    omega
  rw [toll,ite_eq_left E]

theorem both_nonneg (i j : Idx) : 0 ≤ both i j :=
  add_nonneg (toll_nonneg _ _ _) (toll_nonneg _ _ _)

theorem charge (i j : Idx) (a : 322 < i.val+j.val+1) (b : i.val+j.val+1 < 325) :
    1.596 ≤ both i j := by
  unfold both
  rcases (show i.val+j.val+1 = 323 ∨ i.val+j.val+1 = 324 by omega) with h|h
  · rw [toll_eq h]
    exact le_add_of_nonneg_right (toll_nonneg _ _ _)
  rw [toll_eq h]
  exact le_add_of_nonneg_left (toll_nonneg _ _ _)

theorem total_toll (i : Idx) : ∑ j : Idx, both i j = 3.192 := by
  unfold both toll
  rw [sum_add_distrib]
  simp
  norm_num

theorem plus_eq (i j : Idx) :
    node i + node j = 2*b₀ + (i.val:ℝ)*H + (j.val+1:ℝ)*H := by
  unfold node Mesh.left H
  ring

theorem sum_row (t : ℝ) (s : 0 ≤ t) (i : Idx) :
    ∑ j : Idx, cost H t (node i + node j) ≤
      (1+t)*(1.596-0.5344) + 400*(loss H t + 0.000002) := by
  simp_rw [plus_eq]
  rw [along]
  have p := H_pos
  have E : 2*b₀ ≤ 2*b₀ + (i.val:ℝ)*H := le_add_of_nonneg_right (by positivity)
  have L := E.trans (le_add_of_nonneg_right (show 0 ≤ 400*H by positivity))
  exact add_le_add_left (variation_late p s E L) _

end

end Ruler170.Enclose
#print axioms Ruler170.Enclose.sum_row
