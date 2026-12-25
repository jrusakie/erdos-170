import Ruler170.Leech
import Ruler170.Arithmetic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Evaluate the start of the series without enumerating the grid

These lemmas give a check on the normalization and an example. The signed
series theorem and its modulus do not use these estimates.
-/
namespace Ruler170.Beginning
open SparseRulers.Reference Erdos170

private theorem double {x a : ℝ} (h : Real.cos x ≤ a) (l : 0 < Real.cos x) :
    Real.cos (2*x) ≤ 2*a^2-1 := by
  rw [Real.cos_two_mul]
  linarith only [pow_le_pow_left₀ l.le h 2]

private theorem positive {x : ℝ} (h : |x| ≤ 1) : 0 < Real.cos x := by
  have hh := abs_le.mp h
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := x)]

private theorem sine : Real.sin (9/2) < -(9756/10000) := by
  have h1 : Real.cos (3/16) ≤ 98249/100000 := by
    have h := le_of_abs_le (Real.cos_bound (x := 3/16) (by norm_num))
    norm_num at h
    linarith
  have h2 : Real.cos (3/8) ≤ 93058/100000 := by
    have h := double h1 (positive (by norm_num))
    rw [show (2:ℝ)*(3/16)=3/8 by norm_num] at h
    linarith
  have h3 : Real.cos (3/4) ≤ 73197/100000 := by
    have h := double h2 (positive (by norm_num))
    rw [show (2:ℝ)*(3/8)=3/4 by norm_num] at h
    linarith
  have h4 : Real.cos (3/2) ≤ 725/10000 := by
    have h := double h3 (positive (by norm_num))
    rw [show (2:ℝ)*(3/4)=3/2 by norm_num] at h
    linarith
  have h5 : 0 ≤ Real.cos (3/2) := by
    rw [show (3:ℝ)/2=2*(3/4) by norm_num,Real.cos_two_mul]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := 3/4)]
  have hs : 0 < Real.sin (3/2) := by
    rw [show (3:ℝ)/2=2*(3/4) by norm_num,Real.sin_two_mul]
    have h := Real.sin_gt_sub_cube (x := 3/4) (by norm_num) (by norm_num)
    exact mul_pos (mul_pos (by norm_num) (by linarith)) (positive (by norm_num))
  have hs' : 9973/10000 ≤ Real.sin (3/2) := by
    nlinarith [Real.sin_sq_add_cos_sq (3/2), pow_le_pow_left₀ h5 h4 2]
  rw [show (9:ℝ)/2=3*(3/2) by norm_num,Real.sin_three_mul]
  have hsq := pow_le_pow_left₀ (by norm_num) hs' 2
  nlinarith only [hs',mul_le_mul_of_nonneg_right hsq hs.le]

theorem lower : 39/25 < rulerConstant := by
  have h := Leech.cost (9/2) (by norm_num)
  rw [erdos170.answer, value_eq] at h
  nlinarith only [sine,h,one_le_rulerConstant]

private theorem cut_ge {t b : ℕ} (ht : 2 ≤ t) (hcap : b ≤ 3*t)
    (margin : (b:ℝ) + t * (2*Real.sqrt ((2*(t:ℝ)-1)/(t:ℝ)^3)) ≤ t*rulerConstant) :
    b ≤ cut t := by
  obtain ⟨hz,_,hu⟩ := SparseRulers.IntegerSeries.coefficient_bounds ht
  have ht0 : 0 < t := by omega
  have hb : 0 < count t := by
    rw [count_eq ht0] at hz
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hz
    simp at hz
  refine le_min hcap ((threshold ht0 hb).mpr ?_)
  have h := margin.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg t))
  rw [mul_add,mul_one_div] at h
  exact le_of_add_le_add_right h

private theorem elementary_upper : rulerConstant ≤ 7/3 := by
  have h : SparseRulers.IsRuler 6 {0,1,4,6} := by
    refine ⟨?_,?_⟩
    · simp
    · intro d hd h6
      interval_cases d <;> decide
  obtain ⟨μ, hm, hf, hc⟩ := measure_of_ruler (by decide : 0 < 6) h
  apply (rulerConstant_le_mass μ hf).trans (hc.trans ?_)
  rw [show ({0,1,4,6} : Finset ℕ).card = 4 from rfl]
  norm_num
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7), Real.sqrt_nonneg 7]

theorem initial : numerator 0 = 2 := by
  have hlo : 72 ≤ cut 48 := by
    refine cut_ge (by decide) (by decide) ?_
    have h : Real.sqrt ((2*(48:ℝ)-1)/48^3) ≤ 3/100 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    push_cast
    linarith only [h,lower]
  have hhi : cut 48 < 120 := by
    have h := (cut_bounds (by decide : 2 ≤ 48)).1
    push_cast at h
    have h' : (cut 48:ℝ) < 120 := by linarith only [h,elementary_upper]
    exact_mod_cast h'
  rw [numerator,show scale 0 = 48 from rfl]
  omega

private theorem small {n a : ℕ} (ha : numerator n = a) {k : ℕ}
    (l : (k:ℝ) - 1 + 5/8 ≤ 2^n * (39/25:ℝ))
    (h : (2:ℝ)^n * (10001341/6400000:ℝ) + 5/8 < k + 1) : a = k := by
  have hh := abs_sub_le_iff.mp (rounded n)
  rw [ha] at hh
  have hl := mul_lt_mul_of_pos_left lower (by positivity : 0 < (2:ℝ)^n)
  have hu := mul_le_mul_of_nonneg_left Example.upper (by positivity : 0 ≤ (2:ℝ)^n)
  have h₁ : (k:ℝ) < a + 1 := by linarith
  have h₂ : (a:ℝ) < k + 1 := by linarith
  exact Nat.le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast h₂))
    (Nat.le_of_lt_succ (by exact_mod_cast h₁))

theorem prefix_values : Arithmetic.u 0 = 2 ∧ Arithmetic.u 1 = 3 ∧ Arithmetic.u 2 = 6 ∧
    Arithmetic.delta 0 = -1 ∧ Arithmetic.delta 1 = 0 := by
  have h1 : numerator 1 = 3 := small (n:=1) rfl (by norm_num) (by norm_num)
  have h2 : numerator 2 = 6 := small (n:=2) rfl (by norm_num) (by norm_num)
  simp only [Arithmetic.delta,Arithmetic.u_eq,initial,h1,h2,one_add_one_eq_two,zero_add]
  norm_num

end Ruler170.Beginning

open scoped Topology
namespace Erdos170
open Ruler170.Arithmetic

/-- All conclusions in a single statement. The coefficients in this formulation
use only finite sums, products and ordinary integer arithmetic. -/
theorem erdos170.explicit :
    Filter.Tendsto (fun N => F N / √N) Filter.atTop
      (𝓝 ((2:ℝ) + ∑' i : ℕ, (delta i:ℝ)/2^(i+1))) ∧
    (∀ i, -1 ≤ delta i ∧ delta i ≤ 1) ∧
    Summable (fun i : ℕ => |(delta i:ℝ)/2^(i+1)|) ∧
    (∀ n : ℕ, |(2:ℝ) + ∑ i ∈ Finset.range n, (delta i:ℝ)/2^(i+1) -
      erdos170.answer| ≤ (5/8)/2^n) := by
  have h₀ : (u 0:ℝ) = 2 := by rw [u_eq,Ruler170.Beginning.initial]; norm_num
  refine ⟨?_,?_,?_,?_⟩
  · have hv := formula
    rw [h₀] at hv
    rw [← hv]
    exact erdos170
  · intro i
    rw [delta_eq]
    exact Ruler170.digit_range i
  · simp only [delta_eq]
    exact Ruler170.absolute
  · intro n
    have hc := certified n
    rw [h₀] at hc
    exact hc

end Erdos170

#print axioms Erdos170.erdos170.explicit
#print axioms Ruler170.Beginning.prefix_values
