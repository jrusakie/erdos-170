module

public import Ruler170.ExactOutput
public import Ruler170.SameTerms

/-!
# Regrouping the original series with a rational input

The boundaries, the selected integers and the complete block sums use
only the supplied rational approximation. Every block has one or two
terms. No search for rulers occurs in the definitions.
-/

@[expose] public section
open Finset
namespace Ruler170.Exact.Group
open Stationary SparseRulers.Reference
variable (A : ℕ → ℚ)

def index (i : ℕ) := (Regroup.state A i).1

def num (i : ℕ) := (Regroup.state A i).2

def point (i : ℕ) : ℚ := num A i / (2:ℚ)^index A i

def block (i : ℕ) : ℚ := point A (i+1) - point A i

noncomputable def lift (n : ℕ) := (A n:ℝ)

theorem index_cast (i : ℕ) : Regroup.place (lift A) i = index A i := by
  unfold Regroup.place index lift
  rw [Regroup.state_cast]

theorem num_cast (i : ℕ) : Regroup.integer (lift A) i = num A i := by
  unfold Regroup.integer num lift
  rw [Regroup.state_cast]

theorem point_cast (i : ℕ) : Regroup.point (lift A) i = (point A i:ℝ) := by
  rw [Regroup.point,index_cast,num_cast,point,Rat.cast_div,Rat.cast_intCast,
    Rat.cast_pow,Rat.cast_ofNat]

theorem block_cast (i : ℕ) : Regroup.block (lift A) i = (block A i:ℝ) := by
  rw [Regroup.block,point_cast,point_cast,block,Rat.cast_sub]

structure Agreement (c : ℝ) : Prop where
  start : index A 0 = 0
  gap : ∀ i, index A (i+1) = index A i + 1 ∨ index A (i+1) = index A i + 2
  cost : ∀ i, i ≤ index A i ∧ index A i ≤ 2*i
  chosen : ∀ i, num A i = (Arithmetic.u (index A i) : ℤ)
  new : ∀ i, num A i = Short.entry (index A i)
  reviewed : ∀ i, block A i = ∑ n ∈ Ico (index A i) (index A (i+1)),
    (Arithmetic.delta n:ℚ) / 2^(n+1)
  decoded : ∀ i, block A i = ∑ n ∈ Ico (index A i) (index A (i+1)), Short.term n
  truncations : ∀ i, 2 + ∑ j ∈ range i, (block A j:ℝ) = Ruler170.trunc (index A i)
  error : ∀ i, |2 + ∑ j ∈ range i, (block A j:ℝ) - c| ≤ (5/8:ℝ)/2^i
  series : HasSum (fun i ↦ (block A i:ℝ)) (c-2)
  absolute : Summable (fun i ↦ |(block A i:ℝ)|)

variable {d : PolynomialTrial.Main} (checks : d.Core) (identity : d.h = Short.seed.toSpline)
include checks identity

theorem agree (E : rulerConstant = number)
    (H : ∀ n : ℕ, |(A n:ℝ) - number| < (1/2:ℝ)^n) :
    Agreement A rulerConstant := by
  have U : ∀ n, |lift A n - rulerConstant| < (1/2:ℝ)^n := by rw [E]; exact H
  have L := Regroup.old (lift A) U
  have R := Regroup.same (Short.narrow checks identity) (lift A) H
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [index_cast] using L.gap
  · simpa only [index_cast] using L.cost
  · simpa only [index_cast,num_cast] using L.reviewed_integer
  · simpa only [index_cast,num_cast,Short.entry_eq checks identity] using R.1
  · intro i
    apply Rat.cast_injective (α := ℝ)
    simpa only [index_cast,block_cast,Rat.cast_sum,Rat.cast_div,Rat.cast_intCast,
      Rat.cast_pow,Rat.cast_ofNat] using L.reviewed_block i
  · intro i
    apply Rat.cast_injective (α := ℝ)
    simpa only [index_cast,block_cast,Rat.cast_sum,Short.term_eq checks identity] using R.2 i
  · simpa only [index_cast,block_cast] using L.truncations
  · simpa only [block_cast] using L.error
  · have h : Regroup.block (lift A) = fun i ↦ (block A i:ℝ) := funext (block_cast A)
    rw [← h]
    exact L.series
  · simpa only [block_cast] using L.absolute

end Ruler170.Exact.Group
#print axioms Ruler170.Exact.Group.agree
