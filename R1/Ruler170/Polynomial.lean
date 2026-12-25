import Ruler170.Answer
import PolynomialFormula

/-! # The polynomial formula of v2dery, compared with the completed specification -/
open scoped Topology
namespace Erdos170
open SparseRulers.Reference SparseRulers.PolynomialFormula

theorem erdos170.polynomial :
    erdos170.answer = 1 / Real.sqrt (coefficient 1 +
      ∑' j : ℕ, (coefficient (2^(j+1)) - coefficient (2^j))) :=
  tendsto_nhds_unique ((target_eq _).mp erdos170) ruler_minimum_exact

theorem erdos170.polynomial_limit :
    Filter.Tendsto (fun N => F N / √N) Filter.atTop
      (𝓝 (1 / Real.sqrt (coefficient 1 +
        ∑' j : ℕ, (coefficient (2^(j+1)) - coefficient (2^j))))) :=
  (target_eq _).mpr ruler_minimum_exact

private theorem answer_bounds : 1 ≤ erdos170.answer ∧ erdos170.answer ≤ 3 := by
  rw [erdos170.answer, Ruler170.value_eq]
  exact ⟨one_le_rulerConstant, Ruler170.coarse_bound⟩

theorem erdos170.inverse_sq {t : ℕ} (ht : 2 ≤ t) :
    coefficient t - 4/t ≤ 1/erdos170.answer^2 ∧
    1/erdos170.answer^2 ≤ coefficient t + 3/t := by
  rw [erdos170.answer, Ruler170.value_eq]
  exact truncation ht

private theorem invert {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    1 / Real.sqrt y ≤ 1 / Real.sqrt x :=
  one_div_le_one_div_of_le (Real.sqrt_pos.mpr hx) (Real.sqrt_le_sqrt h)

private theorem floor_bounds {t : ℕ} (ht : 64 ≤ t) :
    0 < coefficient t - 4/t ∧ 1/16 ≤ coefficient t := by
  have hc := answer_bounds
  have ht' : (64:ℝ) ≤ t := by exact_mod_cast ht
  have hh : 1 / (9:ℝ) ≤ 1 / erdos170.answer^2 :=
    one_div_le_one_div_of_le (by nlinarith [hc.1]) (by nlinarith [hc.1,hc.2])
  have h := hh.trans (erdos170.inverse_sq (by omega : 2 ≤ t)).2
  have he : 1/(t:ℝ) ≤ 1/64 := one_div_le_one_div_of_le (by norm_num) ht'
  simp only [div_eq_mul_inv] at h he ⊢
  constructor <;> linarith only [h,he]

/-- The order of the endpoints reverses. Positivity on the left of the
inverse-square interval is automatic from t = 64 onwards. -/
theorem erdos170.polynomial_interval {t : ℕ} (ht : 64 ≤ t) :
    1 / Real.sqrt (coefficient t + 3/t) ≤ erdos170.answer ∧
    erdos170.answer ≤ 1 / Real.sqrt (coefficient t - 4/t) := by
  have ha : 0 < erdos170.answer := by linarith [answer_bounds.1]
  obtain ⟨hl,hu⟩ := erdos170.inverse_sq (by omega : 2 ≤ t)
  have he : 1 / Real.sqrt (1 / erdos170.answer^2) = erdos170.answer := by
    rw [Real.sqrt_div (by norm_num),Real.sqrt_one, Real.sqrt_sq ha.le, one_div_div, div_one]
  exact ⟨(invert (by positivity) hu).trans_eq he,
    he.symm.trans_le (invert (floor_bounds ht).1 hl)⟩

/-- A direct absolute error for the polynomial approximation to c. -/
theorem erdos170.polynomial_error {t : ℕ} (ht : 64 ≤ t) :
    |1 / Real.sqrt (coefficient t) - erdos170.answer| ≤ 144/(t:ℝ) := by
  let c := erdos170.answer
  let x := 1 / Real.sqrt (coefficient t)
  have ht0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hc : 0 < c := by dsimp [c]; linarith [answer_bounds.1]
  have hc' : c ≤ 3 := answer_bounds.2
  have hs := (floor_bounds ht).2
  have hp : 0 < coefficient t := by linarith
  have hx : 0 < x := by dsimp [x]; positivity
  have hx' : x ≤ 4 := (invert (by norm_num) hs).trans (by norm_num [Real.sqrt_div])
  have hpow : x^2 * coefficient t = 1 := by
    rw [show x = 1 / Real.sqrt (coefficient t) from rfl,
      div_pow, one_pow, Real.sq_sqrt hp.le, div_mul_cancel₀ _ hp.ne']
  have hs' : |1 / c^2 - coefficient t| ≤ 4/(t:ℝ) := by
    obtain ⟨hl,hu⟩ := erdos170.inverse_sq (by omega : 2 ≤ t)
    dsimp [c]
    apply abs_sub_le_iff.mpr
    constructor <;> linarith [show 3/(t:ℝ) ≤ 4/t by gcongr; norm_num]
  have hid : (x-c)*(x+c) = (1/c^2 - coefficient t)*(x^2*c^2) := by
    rw [sub_mul (1/c^2), show 1/c^2*(x^2*c^2) = x^2 by field_simp]
    linear_combination c^2*hpow
  have hlim : x^2*c^2 ≤ 36*(x+c) := by
    have h : x*c^2 ≤ 4*3^2 := by gcongr
    nlinarith only [mul_le_mul_of_nonneg_left h hx.le, hc]
  change |x - c| ≤ 144/(t:ℝ)
  apply (mul_le_mul_iff_left₀ (show 0 < x+c by positivity)).mp
  rw [← abs_of_pos (show 0 < x+c by positivity), ← abs_mul, hid, abs_mul,
    abs_of_pos (show 0 < x^2*c^2 by positivity), abs_of_pos (show 0 < x+c by positivity)]
  exact (mul_le_mul hs' hlim (by positivity) (by positivity)).trans_eq (by ring)

end Erdos170

#print axioms Erdos170.erdos170.polynomial
#print axioms Erdos170.erdos170.polynomial_error
