module

public import Ruler170.WeightApprox

/-! Splitting each cell in half preserves feasibility and the represented measure. -/

@[expose] public section
open Real MeasureTheory Set
open Finset (range)
namespace Ruler170.Weights

def twice (v : ℕ → ℕ) (i : ℕ) := 2*v (i/2)

theorem index_double (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    index (2*m) x / 2 = index m x := by
  let a := x*m
  have ha : 0 ≤ a := by unfold a; positivity
  have u : ⌈a*2⌉₊ ≤ 2*⌈a⌉₊ := by
    apply Nat.ceil_le.mpr
    push_cast
    linarith only [Nat.le_ceil a]
  have v : 2*⌈a⌉₊ < ⌈a*2⌉₊ + 2 := by
    have H : (2:ℝ)*⌈a⌉₊ < (⌈a*2⌉₊:ℝ) + 2 := by
      linarith only [Nat.ceil_lt_add_one ha,Nat.le_ceil (a*2)]
    exact_mod_cast H
  rw [index,index,show x*((2*m:ℕ):ℝ) = a*2 by unfold a; push_cast; ring]
  change (⌈a*2⌉₊-1)/2 = ⌈a⌉₊-1
  omega

theorem same_density (m : ℕ) (v : ℕ → ℕ) :
    density (2*m) (twice v) = density m v := by
  funext x
  by_cases e : x ∈ Icc (0:ℝ) 1
  · rw [density,density,indicator_of_mem e,indicator_of_mem e,height,height,twice,index_double m e.1]
    push_cast
    exact mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)
  rw [density,density,indicator_of_notMem e,indicator_of_notMem e]

theorem same_head (m A : ℕ) :
    ((4*A:ℕ):ℝ)/((2*m:ℕ):ℝ)^2 = (A:ℝ)/m^2 := by
  push_cast
  rw [mul_pow,show (2:ℝ)^2=4 by norm_num]
  exact mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)

theorem twice_total (m A : ℕ) (v : ℕ → ℕ) :
    total (2*m) (4*A) (twice v) = 4*total m A v := by
  unfold total
  rw [Nat.mul_add 4 A]
  congr 1
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_succ,ih,twice,twice]
    rw [show (2*m+1)/2=m by omega,show 2*m/2=m by omega]
    omega

variable {m A : ℕ} {v : ℕ → ℕ} (hm : 0 < m)
include hm

theorem Ordered.of_lags (h : Ordered m v)
    (p : ∀ t ∈ Icc (0:ℝ) 1, 1 ≤ (A:ℝ)/m^2 * density m v t + phi (density m v) t) :
    Valid m A v := by
  refine ⟨h,fun j hj ↦ ?_⟩
  have e : edge m (j+1) ∈ cell m j := by
    exact ⟨div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self j)
      (by positivity : 0 < (m:ℝ)),le_rfl⟩
  have t := p _ (inside hm (Finset.mem_range.mp hj) e)
  rw [density_at hm v (Finset.mem_range.mp hj) e,
    ← tally_eq hm,le_div_iff₀ (by positivity : 0 < (m:ℝ)^3),one_mul] at t
  exact_mod_cast t

theorem Valid.double (h : Valid m A v) :
    Valid (2*m) (4*A) (twice v) := by
  have o : Ordered (2*m) (twice v) := by
    intro i hi j hj hij
    rw [Finset.mem_range] at hi hj
    exact Nat.mul_le_mul_left 2 (h.1 (i/2) (Finset.mem_range.mpr (by omega))
      (j/2) (Finset.mem_range.mpr (by omega)) (by omega))
  apply o.of_lags (by positivity)
  rw [same_head,same_density]
  exact h.lag hm

theorem minimum_double : minimum (2*m) ≤ 4*minimum m := by
  obtain ⟨u,T,E⟩ := attained m
  rw [← E,cost,← twice_total]
  exact (T.double hm).minimum_le

end Ruler170.Weights
#print axioms Ruler170.Weights.minimum_double
