module

public import Ruler170.BinomialRow

/-!
# Expressing (2x-1)^r on the degree-n Bernstein basis
-/

@[expose] public section
open Real Set Finset
noncomputable section

namespace Ruler170.Bernstein

def padding (n r s k : ℕ) : ℝ :=
  if s ≤ k then (n-r).choose (k-s) else 0

def centered (n r k : ℕ) : ℝ :=
  (∑ s ∈ range (r+1), (-1:ℝ)^(r-s)*r.choose s*padding n r s k)/n.choose k

theorem elevate {s r n : ℕ} (a : s ≤ r) (b : r ≤ n) (x : ℝ) :
    (∑ k ∈ range (n+1), padding n r s k*x^k*(1-x)^(n-k)) = x^s*(1-x)^(r-s) := by
  let f (k : ℕ) := padding n r s k*x^k*(1-x)^(n-k)
  have z : ∑ k ∈ range s, f k = 0 := by
    refine sum_eq_zero fun k hk ↦ ?_
    have h := not_le.mpr (mem_range.mp hk)
    simp [f,padding,h]
  have E : ∑ k ∈ range (n+1), f k = ∑ k ∈ range (s+(n-r+1)), f k := by
    symm
    apply sum_subset (range_mono (by omega))
    intro k hk nk
    simp only [Finset.mem_range] at hk nk
    have H := Nat.choose_eq_zero_of_lt (by omega : n-r < k-s)
    simp [f,padding,show s ≤ k by omega,H]
  rw [E,sum_range_add,z,zero_add]
  calc
    _ = ∑ i ∈ range (n-r+1), (x^s*(1-x)^(r-s))*basis (n-r) i x := by
      refine sum_congr rfl fun i hi ↦ ?_
      have c := mem_range.mp hi
      simp only [f,padding,le_add_iff_nonneg_right,Nat.zero_le,ite_true,Nat.add_sub_cancel_left,
        basis,show n-(s+i)=(r-s)+(n-r-i) by omega,pow_add]
      ring
    _ = _ := by rw [← mul_sum,total,mul_one]

theorem centered_value {r n : ℕ} (b : r ≤ n) (x : ℝ) :
    atZero n x (centered n r) = (2*x-1)^r := by
  rw [formula]
  calc
    _ = ∑ k ∈ range (n+1), ∑ s ∈ range (r+1),
        (-1:ℝ)^(r-s)*r.choose s*(padding n r s k*x^k*(1-x)^(n-k)) := by
      refine sum_congr rfl fun k hk ↦ ?_
      have p : (0:ℝ) < n.choose k := by
        exact_mod_cast Nat.choose_pos (show k ≤ n by simpa using hk)
      rw [basis,centered]
      field_simp
      simp only [mul_sum]
      exact sum_congr rfl fun i _ ↦ by ring
    _ = (x + (-(1-x)))^r := by
      rw [sum_comm,add_pow]
      refine sum_congr rfl fun s hs ↦ ?_
      rw [← mul_sum,elevate (by simpa using hs) b x,show (-(1-x))^(r-s)=(-1:ℝ)^(r-s)*(1-x)^(r-s) by rw [← mul_pow,neg_one_mul]]
      ring
    _ = _ := by ring

end Ruler170.Bernstein
#print axioms Ruler170.Bernstein.centered_value
