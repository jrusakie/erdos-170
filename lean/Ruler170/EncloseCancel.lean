module

public import Ruler170.EnclosePotential
public import Ruler170.Sampled

/-!
# Cancellation in both directions on the mesh
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

noncomputable section

open Finset
open Ruler170.Stationary.Mesh

theorem telescope (n : ℕ) (f : Fin n → ℝ) (z : ℕ → ℝ) (K : ℝ)
    (e : ∀ j : Fin n, f j = z (j.val+1) - z j.val + K) :
    ∑ j, f j = z n - z 0 + n*K := by
  simp_rw [e]
  rw [sum_add_distrib,Fin.sum_univ_eq_sum_range (fun j ↦ z (j+1) - z j),
    sum_range_sub,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem along (h t x : ℝ) :
    ∑ j : Idx, cost h t (x + (j.val+1:ℝ)*h) =
    U h t (x+400*h) - U h t x + 400*(loss h t + 0.000002) := by
  have E := telescope 400 (fun j ↦ cost h t (x + (j.val+1:ℝ)*h))
    (fun n ↦ U h t (x+n*h)) (loss h t + 0.000002) (by
      intro j
      rw [cost_eq,Nat.cast_add,Nat.cast_one]
      rw [show x+((j.val:ℝ)+1)*h-h = x+j.val*h by ring])
  simpa only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_ofNat] using E

theorem against (h t x : ℝ) :
    ∑ j : Idx, cost h t (x - (j.val:ℝ)*h) =
    U h t x - U h t (x-400*h) + 400*(loss h t + 0.000002) := by
  have E := telescope 400 (fun j ↦ cost h t (x - (j.val:ℝ)*h))
    (fun n ↦ -U h t (x-n*h)) (loss h t + 0.000002) (by
      intro j
      rw [cost_eq,Nat.cast_add,Nat.cast_one]
      rw [show x-((j.val:ℝ)+1)*h = x-(j.val:ℝ)*h-h by ring]
      ring)
  simpa only [Nat.cast_zero,zero_mul,sub_zero,Nat.cast_ofNat,neg_sub_neg] using E

def H := dx b₀

theorem H_pos : 0 ≤ H := by norm_num [H,dx,b₀]

theorem diff_row (k : Side) (t : ℝ) (s : 0 ≤ t) (i : Idx) :
    ∑ j : Idx, cost H t (Mesh.diff k (node i) (node j)) ≤
      (1+t)*1.596 + (1+2*t)*4*H + 400*(loss H t + 0.000002) := by
  cases k with
  | primal =>
    have E (j : Idx) : Mesh.diff .primal (node i) (node j) =
        -(i.val:ℝ)*H-H+(j.val+1:ℝ)*H := by
      unfold node Mesh.left H
      rw [Mesh.diff]
      ring
    simp_rw [E]
    rw [along]
    exact add_le_add_left (variation H_pos s _ _) _
  | dual =>
    have E (j : Idx) : Mesh.diff .dual (node i) (node j) =
        (i.val:ℝ)*H-(j.val:ℝ)*H := by
      unfold node Mesh.left H
      rw [Mesh.diff]
      ring
    simp_rw [E]
    rw [against]
    exact add_le_add_left (variation H_pos s _ _) _

end

end Ruler170.Enclose
#print axioms Ruler170.Enclose.diff_row
