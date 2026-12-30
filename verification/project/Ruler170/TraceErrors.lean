module

public import Ruler170.TraceExact

/-!
# Only scalar comparisons are needed for the moving endpoint

The endpoint lies to the left of the mesh reference. The tolerance
is inherited from the stationary equations.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Trace
open Ruler170.Stationary (b₀)

def Off (s : ℝ) := |s| ∉ Pair.window b₀

theorem ok {s : ℝ} (p : Off s) : s ∉ Pair.window b₀ ∧ -s ∉ Pair.window b₀ := by
  have E : 0 < b₀-Pair.ε := by norm_num [b₀,Pair.ε]
  unfold Off at p
  constructor
  · intro h
    exact p (by rw [abs_of_pos (E.trans_le h.1)]; exact h)
  intro h
  have N : s < 0 := neg_pos.mp (E.trans_le h.1)
  exact p (by rw [abs_of_neg N]; exact h)

structure Near (b : ℝ) : Prop where
  pos : 0 < b
  side : b ≤ b₀
  small : b₀-b ≤ Pair.ε

theorem Near.abs {b : ℝ} (t : Near b) : |b-b₀| ≤ Pair.ε := by
  rw [abs_of_nonpos (sub_nonpos.mpr t.side),neg_sub]
  exact t.small

theorem Near.smooth {b : ℝ} (t : Near b) : |exp (4*(b-b₀))-1| ≤ 1e-37 := by
  have H := Real.add_one_le_exp (4*(b-b₀))
  have J := Real.exp_le_one_iff.mpr (show 4*(b-b₀) ≤ 0 by linarith only [t.side])
  have K := t.small
  unfold Pair.ε at K
  exact abs_le.mpr ⟨by linarith only [K,H],by linarith only [J]⟩

theorem Near.pair {b x y : ℝ} (t : Near b) (p : Off (x-y)) :
    (pairKernel b).val x y = (pairKernel b₀).val x y := by
  obtain ⟨h,g⟩ := ok p
  rw [neg_sub] at g
  simp only [pairKernel,Forms.strip,Array2.sym,block,Pair.outside t.abs h,Pair.outside t.abs g]

structure Errors (A : Plan) (c : Recipe) (r : ℝ) : Prop where
  sizes : ∀ t ∈ Icc (0:ℝ) 1, |primary c r t| ≤ 5000 ∧ |A.diff r t| ≤ 5000
  regular : ∀ t ∈ Icc (0:ℝ) 1, t ∉ Pair.window b₀ → |primary c r t - A.diff r t| ≤ 1e-14
  line : ∀ t ∈ Icc (0.21:ℝ) 2.12, |secondary c r t - A.line r t| ≤ 1e-14

namespace Errors
variable {A : Plan} {c : Recipe} {r : ℝ} (e : Errors A c r)

theorem signs (s : ℝ) :
    primary c r |s| = primary c r s ∧ A.diff r |s| = A.diff r s := by
  rcases le_total 0 s with h|h
  · simp [abs_of_nonneg h]
  rw [abs_of_nonpos h,primary_even]
  simp [Plan.diff]

include e

theorem bound {s : ℝ} (h : |s| ≤ 1) : |primary c r s| ≤ 5000 ∧ |A.diff r s| ≤ 5000 := by
  have H := e.sizes |s| ⟨abs_nonneg _,h⟩
  rwa [(signs (A := A) (c := c) (r := r) s).1,(signs (A := A) (c := c) (r := r) s).2] at H

theorem outside {s : ℝ} (h : |s| ≤ 1) (p : Off s) : |primary c r s - A.diff r s| ≤ 1e-14 := by
  have H := e.regular |s| ⟨abs_nonneg _,h⟩ p
  rwa [(signs (A := A) (c := c) (r := r) s).1,(signs (A := A) (c := c) (r := r) s).2] at H

end Errors
end Trace
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Trace.Errors.outside
