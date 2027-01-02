module

public import Ruler170.EncloseCutoff

/-!
# Uniform oscillation bounds for all rows, with no numerical hypotheses
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

noncomputable section

open Finset
open Ruler170.Stationary.Mesh

def budget (t : ℝ) :=
  ((1+t)*1.596 + (1+2*t)*4*H + 400*(loss H t + 0.000002)) +
  ((1+t)*(1.596-0.5344) + 400*(loss H t + 0.000002) + 3.192)

/-- The table for any function with the two local bounds. -/
theorem table_of {f : ℝ → ℝ} (k : Side) {d t L : ℝ} (s : 0 ≤ t) (u : t ≤ 0.096)
    (e : H+2*d ≤ (1+t)*H) (c : budget t ≤ L)
    (near : ∀ x y, |y-x| ≤ (1+t)*H → x ≤ 1 → y ≤ 1 → |f y - f x| ≤ cost H t x)
    (far : ∀ (i j : Idx) (y : ℝ), |y-(node i+node j)| ≤ (1+t)*H →
      |f y - f (node i+node j)| ≤ cost H t (node i+node j) + both i j) :
    Oscillation k f d L := by
  refine ⟨fun i j ↦ cost H t (Mesh.diff k (node i) (node j)) +
      (cost H t (node i + node j) + both i j),?_,?_⟩
  · intro i
    rw [sum_add_distrib,sum_add_distrib,total_toll]
    exact (add_le_add (diff_row k t s i) (add_le_add_left (sum_row t s i) _)).trans c
  intro i j x y a b
  change |x-node i| ≤ H/2+d at a
  change |y-node j| ≤ H/2+d at b
  obtain ⟨m,n⟩ := abs_le.mp a
  obtain ⟨l,r⟩ := abs_le.mp b
  have E : |Mesh.diff k x y - Mesh.diff k (node i) (node j)| ≤ (1+t)*H := by
    cases k <;> simp only [Mesh.diff,abs_le] <;> constructor <;> linarith only [m,n,l,r,e]
  have F : |x+y-(node i+node j)| ≤ (1+t)*H := by
    exact abs_le.mpr ⟨by linarith only [m,l,e],by linarith only [n,r,e]⟩
  have C := difference k i j
  have D := near _ _ E
    (C.trans (by norm_num)) (by linarith only [C,(abs_le.mp (E.trans (radius u))).2])
  have A := far i j (x+y) F
  unfold Mesh.sample Mesh.kernel
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add D A)

theorem table (k : Side) {d t L : ℝ} (s : 0 ≤ t) (u : t ≤ 0.096)
    (e : H+2*d ≤ (1+t)*H) (c : budget t ≤ L) :
    Oscillation k seed.val d L :=
  table_of k s u e c (smooth H_pos s (u.trans (by norm_num : (0.096:ℝ) ≤ 1)))
    (fun i j y ↦ sum_charge s u i j y)

theorem fixed (k : Side) : Oscillation k seed.val 0 5.86 :=
  table (t:=0) k le_rfl (by norm_num) (by norm_num) (by norm_num [budget,loss,H,dx,b₀])

theorem moving (k : Side) : Oscillation k seed.val 0.0001 6.12 :=
  table (t:=0.096) k (by norm_num) le_rfl (by norm_num [H,dx,b₀])
    (by norm_num [budget,loss,H,dx,b₀])

end

end Ruler170.Enclose
#print axioms Ruler170.Enclose.moving
