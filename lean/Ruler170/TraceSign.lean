module

public import Ruler170.TraceGrid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Symmetry and positivity conditions for the five finite tests

The entrywise error and integer row tests are the only hypotheses
about those matrices. Positivity of the gap and the quadratic form
of the gradient matrix follow separately.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Trace
open Ruler170.Stationary (b₀)

def First := ({0.6219,0.6303} : Set ℝ)
def Second := ({-0.0048,0.0071} : Set ℝ)

theorem low {a : ℝ} (p : a ∈ First) : 0.62 ≤ a := by
  rcases (show a = 0.6219 ∨ a = 0.6303 from p) with h|h <;> rw [h] <;> norm_num

theorem gap_pos {a : ℝ} (p : a ∈ First) : 0 < gap a := by
  have E := Real.one_sub_sq_div_two_le_cos (x := √0.95)
  rw [sq_sqrt (by norm_num)] at E
  have L : (1-0.95/2)^2 ≤ κ := pow_le_pow_left₀ (by norm_num) E _
  unfold gap diagonalTerm radius Gram.margin
  rcases (show a = 0.6219 ∨ a = 0.6303 from p) with h|h <;> rw [h] <;> linarith only [L]

def Sign (M : Form) :=
  ∃ (H L : Cell → Cell → ℤ) (b : ℝ),
    (∀ i j, |2^60*M i j-H i j| ≤ b) ∧
    ∀ i, 1416 * b ≤ ∑ j, Gram.signed (Gram.residual H L) i j

theorem Sign.test {M : Form} (t : Sign M) (h : ∀ i j, M i j = M j i) : Gram.Test M := by
  obtain ⟨H,L,b,p,q⟩ := t
  exact ⟨H,L,b,h,p,by simpa only [Cell,Fintype.card_fin,Nat.cast_ofNat] using q⟩

theorem D_symm (i j : Cell) : Band.D i j = Band.D j i := by
  rw [Band.D_eq,← Band.gram,← Band.gram]
  simp_rw [mul_comm (Band.delta i _) (Band.delta j _)]

theorem pair_check (i j : Cell) : Gram.pairCheck E i j = Gram.pairCheck E j i := by
  rw [Gram.pairCheck,Gram.pairCheck,pair_symm i j,Gram.unit,Gram.unit]
  simp only [eq_comm]

namespace Plan
variable (A : Plan)

def sign (a r : ℝ) := Gram.schur (A.matrix a r) Band.D a (gap a)

theorem sign_symm (a r : ℝ) (i j : Cell) : A.sign a r i j = A.sign a r j i := by
  have E : A.matrix a r i j = A.matrix a r j i := by
    change A.grid.M a r i j = A.grid.M a r j i
    rw [A.assembled,Action.entry_swap]
  unfold sign Gram.schur Gram.combine
  rw [E,D_symm i j,Gram.unit,Gram.unit]
  simp only [eq_comm]

structure Tests : Prop where
  pair : Sign (Gram.pairCheck E)
  four : ∀ a ∈ First, ∀ r ∈ Second, Sign (A.sign a r)

theorem valid (e : A.Tests) : A.grid.Valid :=
  ⟨Band.certified.nonneg,e.pair.test pair_check,fun a p r q ↦
    ⟨gap_pos p,(e.four a p r q).test (A.sign_symm a r)⟩⟩

end Plan
end Trace
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Trace.Plan.valid
