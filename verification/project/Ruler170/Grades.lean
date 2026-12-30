module

public import Ruler170.Rate

/-!
# Finite Cauchy products and causal recursion

All sums in the approximation theorem are finite. The antidiagonals below
are the orders in the quadratic recurrence.
-/

@[expose] public section
open Finset
noncomputable section

namespace Ruler170.Stationary.Series

def square (n : ℕ) := range (n+1) ×ˢ range (n+1)
def degree (p : ℕ × ℕ) := p.1 + p.2
def diagonal (n : ℕ) := (square n).filter (fun p ↦ degree p = n)
def low (n k : ℕ) := (square n).filter (fun p ↦ degree p < k)
def high (n : ℕ) := (square n).filter (fun p ↦ n ≤ degree p)

theorem index {n : ℕ} {p : ℕ × ℕ} (h : p ∈ diagonal n) :
    p.1 ≤ n ∧ p.2 ≤ n ∧ p.1 + p.2 = n := by
  have E := (mem_filter.mp h).2
  unfold degree at E
  omega

theorem collect (n k : ℕ) (hk : k ≤ n+1) (f : ℕ × ℕ → ℝ) :
    (∑ j ∈ range k, ∑ p ∈ diagonal j, f p) = ∑ p ∈ low n k, f p := by
  have m (p) (hp : p ∈ low n k) : degree p ∈ range k :=
    mem_range.mpr (mem_filter.mp hp).2
  rw [← sum_fiberwise_of_maps_to m]
  refine sum_congr rfl fun j hj ↦ sum_congr ?_ fun _ _ ↦ rfl
  apply Finset.ext
  intro p
  have hj' := mem_range.mp hj
  have inside {i : ℕ} (u : degree p = j) (v : j ≤ i) : p ∈ square i := by
    unfold degree at u
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  constructor
  · intro h
    have e : degree p = j := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨inside e (by omega),e.trans_lt hj'⟩,e⟩
  · intro h
    have e : degree p = j := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨inside e le_rfl,e⟩

theorem rest (n : ℕ) (f : ℕ × ℕ → ℝ) :
    (∑ p ∈ square n, f p) - ∑ j ∈ range n, ∑ p ∈ diagonal j, f p =
    ∑ p ∈ high n, f p := by
  rw [collect n n (by omega)]
  have e := sum_filter_add_sum_filter_not (square n) (fun p ↦ degree p < n) f
  simp only [not_lt] at e
  unfold low high
  linarith only [e]

def grow {α : Type} [Zero α] (F : ℕ → (ℕ → α) → α) : ℕ → α
  | 0 => 0
  | n+1 => F n (fun i ↦ if _h : i ≤ n then grow F i else 0)
termination_by n => n

theorem grow_step {α : Type} [Zero α] {F : ℕ → (ℕ → α) → α}
    (n : ℕ) (causal : ∀ X Y : ℕ → α, (∀ i ≤ n, X i = Y i) → F n X = F n Y) :
    grow F (n+1) = F n (grow F) := by
  rw [grow]
  exact causal _ _ (by intro i hi; simp [hi])

def rhsSize (n : ℕ) (r : ℕ → ℝ) :=
  (if n = 0 then 0.000004 else 0:ℝ) + 0.013*r n +
    ∑ p ∈ diagonal n, 2*r p.1*r p.2

def radius := grow (fun n r ↦ 15*rhsSize n r)

theorem start : radius 0 = 0 := by unfold radius; rw [grow]

theorem recurrence (n : ℕ) : radius (n+1) = 15*rhsSize n radius := by
  apply grow_step
  intro X Y eq
  have e := sum_congr (s₁ := diagonal n) (s₂ := diagonal n) (f := fun p ↦ 2*X p.1*X p.2)
    (g := fun p ↦ 2*Y p.1*Y p.2) rfl (fun p hp ↦ by
      rw [eq p.1 (index hp).1,eq p.2 (index hp).2.1])
  unfold rhsSize
  rw [eq n le_rfl,e]

theorem positive (n : ℕ) : 0 ≤ radius n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [start]
    | succ k =>
      rw [recurrence,rhsSize]
      apply mul_nonneg (by norm_num)
      have hk := ih k (by omega)
      apply add_nonneg
      · split <;> positivity
      · refine sum_nonneg fun p hp ↦ ?_
        obtain ⟨hl,hr,_⟩ := index hp
        exact mul_nonneg (mul_nonneg (by norm_num) (ih _ (by omega))) (ih _ (by omega))

def wt (i : ℕ) := 2^i*radius i
def total (n : ℕ) := ∑ i ∈ range (n+1), wt i

theorem wt_nonneg (i) : 0 ≤ wt i := mul_nonneg (by positivity) (positive i)

theorem total_nonneg (n) : 0 ≤ total n := sum_nonneg fun _ _ ↦ wt_nonneg _

theorem rectangle (n) :
    (∑ p ∈ square n, 2*wt p.1*wt p.2) = 2*(total n)^2 := by
  rw [square, sum_product]
  simp only [← mul_sum, ← sum_mul, total, sq]
  ring

end Ruler170.Stationary.Series
#print axioms Ruler170.Stationary.Series.recurrence
