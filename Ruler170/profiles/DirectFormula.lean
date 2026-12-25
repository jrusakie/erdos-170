module

public import Profiles.IndependentDigits

/-!
# The explicit series and the original question through the all-span profile theorem

This route does not use the anonymous limit theorem, its cost-transfer lemma,
the measure rounding estimate, or the earlier identification of the answer.
-/
@[expose] public section
open Filter Finset
open scoped Topology Real
open Ruler170.Arithmetic
namespace Ruler170.FiniteBound

theorem finite_sum (n : ℕ) :
    (2:ℝ) + ∑ i ∈ range n, (delta i:ℝ)/2^(i+1) = trunc n := by
  have h : (numerator 0:ℝ)=2 := by rw [←same_u,start]; norm_num
  nth_rw 1 [← h]
  simp only [same_digits]
  exact partial_sum n

theorem sum_digits :
    HasSum (fun i : ℕ ↦ (delta i:ℝ)/2^(i+1)) (C-2) := by
  have h : Summable (fun n ↦ trunc n-C) := by
    have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
      (by norm_num)).mul_left (5/8)
    apply hg.of_norm_bounded
    intro n
    rw [Real.norm_eq_abs, one_div_pow, ← div_eq_mul_one_div]
    exact error n
  have he := SparseRulers.Reference.hasSum_differences (u:=trunc) h
  have ez := finite_sum 0
  rw [range_zero,sum_empty,add_zero] at ez
  rw [←ez] at he
  simp only [same_digits]
  change HasSum term (C-2)
  simpa only [← step] using he

theorem identification :
    (2:ℝ) + ∑' i : ℕ, (delta i:ℝ)/2^(i+1) = C := by
  rw [sum_digits.tsum_eq,add_sub_cancel]

end Ruler170.FiniteBound

namespace Erdos170
open Ruler170.FiniteBound

theorem direct_formula :
    Tendsto (fun n ↦ (F n:ℝ)/Real.sqrt n) atTop
      (𝓝 ((2:ℝ)+∑' i : ℕ, (delta i:ℝ)/2^(i+1))) ∧
    (∀ i, -1 ≤ delta i ∧ delta i ≤ 1) ∧
    Summable (fun i : ℕ ↦ |(delta i:ℝ)/2^(i+1)|) ∧
    (∀ n : ℕ, |(2:ℝ) + ∑ i ∈ range n, (delta i:ℝ)/2^(i+1) -
      ((2:ℝ)+∑' i : ℕ, (delta i:ℝ)/2^(i+1))| ≤ (5/8)/2^n) := by
  refine ⟨?_,?_,sum_digits.summable.abs,?_⟩
  · rw [identification]
    exact via_profiles
  · intro i
    rw [same_digits]
    exact digit_range _
  · intro n
    rw [finite_sum,identification]
    exact error n

theorem alternative :
    Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 erdos170.answer) := by
  have h := direct_formula.1
  have hz : (2:ℝ)=(Ruler170.numerator 0:ℝ) := by rw [←same_u,start]; norm_num
  unfold erdos170.answer Ruler170.value
  rw [←hz]
  simp only [same_digits] at h
  exact h

end Erdos170
#print axioms Erdos170.direct_formula
#print axioms Erdos170.alternative
