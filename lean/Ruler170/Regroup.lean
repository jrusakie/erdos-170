module

public import Ruler170.Thirds
public import Ruler170.Prefix
public import Ruler170.Arithmetic

/-!
# Computing blocks of the earlier series

Given any approximations of the specified accuracy, the executable
selection rule recovers a cofinal subsequence of the original integer
numerators. Every block contains one or two terms. The algorithm for
the blocks has no access to the finite search, the rulers or the limit.
-/

@[expose] public section
open Finset SparseRulers.Reference
noncomputable section

namespace Ruler170.Regroup
variable (A : ℕ → ℝ)

def place (i : ℕ) := (state A i).1
def integer (i : ℕ) := (state A i).2
def point (i : ℕ) : ℝ := integer A i / (2:ℝ)^place A i
def block (i : ℕ) : ℝ := point A (i+1) - point A i
def sum (A : ℕ → ℝ) : ℝ := 2 + ∑' i, block A i

/-- All requests are exact comparisons on the given approximation.
The scaled error margin is 1/96 below the required 3/8. -/
theorem select {c : ℝ} (ha : ∀ n, |A n-c| < (1/2:ℝ)^n)
    (u : ℕ → ℤ) (start : u 0 = 2)
    (bound : ∀ j, |(u j:ℝ)-2^j*c| ≤ 5/8) (i : ℕ) :
    integer A i = u (place A i) := by
  cases i with
  | zero => exact start.symm
  | succ i =>
    let n := place A i + 1
    exact recover (n := n) (ha (n+6)) (bound (choose n (A (n+6))).1)

theorem initial : point A 0 = 2 := by simp [point,integer,place,state]

theorem sums (i : ℕ) : 2 + ∑ j ∈ range i, block A j = point A i := by
  unfold block
  rw [sum_range_sub,initial]
  ring

theorem over_interval {u : ℕ → ℝ} (h : ∀ i, 2 + ∑ j ∈ range (place A i), u j = point A i)
    (i : ℕ) : block A i = ∑ n ∈ Ico (place A i) (place A (i+1)), u n := by
  have H := lengths A i
  have e : place A i ≤ place A (i+1) := by unfold place; omega
  rw [block,← h,← h,← sum_range_add_sum_Ico u e]
  ring

structure Old (c : ℝ) : Prop where
  start : place A 0 = 0
  gap : ∀ i, place A (i+1) = place A i + 1 ∨ place A (i+1) = place A i + 2
  cost : ∀ i, i ≤ place A i ∧ place A i ≤ 2*i
  exact_integer : ∀ i, integer A i = (numerator (place A i) : ℤ)
  exact_block : ∀ i, block A i = ∑ n ∈ Ico (place A i) (place A (i+1)), term n
  reviewed_integer : ∀ i, integer A i = (Arithmetic.u (place A i) : ℤ)
  reviewed_block : ∀ i, block A i = ∑ n ∈ Ico (place A i) (place A (i+1)),
    (Arithmetic.delta n:ℝ) / 2^(n+1)
  truncations : ∀ i, 2 + ∑ j ∈ range i, block A j = trunc (place A i)
  error : ∀ i, |2 + ∑ j ∈ range i, block A j - c| ≤ (5/8:ℝ)/2^i
  series : HasSum (block A) (c-2)
  absolute : Summable (fun n => |block A n|)

theorem old (ha : ∀ n, |A n-rulerConstant| < (1/2:ℝ)^n) :
    Old A rulerConstant := by
  have h : ∀ i, integer A i = (numerator (place A i) : ℤ) :=
    select A ha (fun i => (numerator i:ℤ)) (by simp [Harmonic.head]) (by
      intro j
      simpa only [Int.cast_natCast] using rounded j)
  have f (i : ℕ) : point A i = trunc (place A i) := by
    simp only [point,h,Int.cast_natCast,trunc]
  have blocks := over_interval A (u := term) (fun i => by
    rw [f,← partial_sum,Harmonic.head]
    norm_num)
  have err (i : ℕ) : |point A i - rulerConstant| ≤ (5/8:ℝ)/2^i := by
    rw [f]
    refine (Ruler170.error _).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (positions A i).1)
  have hsum : HasSum (block A) (rulerConstant-2) := by
    let e i := point A i - rulerConstant
    have H : Summable e := by
      have g := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
        (by norm_num)).mul_left (5/8)
      apply g.of_norm_bounded
      intro i
      rw [Real.norm_eq_abs,one_div_pow,← div_eq_mul_one_div]
      exact err i
    have B : Summable (fun i : ℕ => e (i+1)) :=
      H.comp_injective (fun _ _ h' => Nat.add_right_cancel h')
    have step : block A = fun i => e (i+1) - e i := by
      funext i
      simp only [block,e,sub_sub_sub_cancel_right]
    have C : (∑' i : ℕ, e (i+1)) - ∑' i, e i = rulerConstant - 2 := by
      rw [H.tsum_eq_zero_add]
      simp [e,initial]
    rw [step,← C]
    exact B.hasSum.sub H.hasSum
  exact ⟨rfl,lengths A,positions A,h,blocks,by simpa only [Arithmetic.u_eq] using h,
    by simpa only [Arithmetic.delta_eq,term] using blocks,fun i => (sums A i).trans (f i),
    fun i => by rw [sums]; exact err i,hsum,hsum.summable.abs⟩

end Ruler170.Regroup
#print axioms Ruler170.Regroup.old
