module

public import Ruler170.Algorithm
public import IntegerSeries

@[expose] public section

/-!
# Verified modulus for the signed expansion

Only `coefficient_bounds` and an elementary feasible mass are used in this
part of the argument. In particular neither an attained infimum nor the
auxiliary decimal enclosure is needed.
-/
namespace Ruler170
open SparseRulers SparseRulers.Reference Finset

theorem statistic_eq (m k K : ℕ) :
    statistic m k K = IntegerSeries.best m k K := by
  have he : finAntidiagonal m K = piAntidiag (univ : Finset (Fin m)) K := by
    ext a
    simp
  unfold statistic IntegerSeries.best
  rw [he]
  rfl

theorem count_eq {t : ℕ} (ht : 0 < t) :
    IntegerSeries.coefficient t = (count t : ℝ) / (t:ℝ)^5 := by
  unfold count IntegerSeries.coefficient
  rw [statistic_eq]
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  field_simp

theorem coarse_bound : rulerConstant ≤ 3 := by
  have h : IsRuler 1 {0,1} := by
    constructor
    · simp
    · intro d hd hd'
      have : d = 1 := by omega
      exact ⟨0, by simp, by simp [this]⟩
  obtain ⟨μ, hm, hf, hc⟩ := measure_of_ruler (by decide : 0 < 1) h
  apply (rulerConstant_le_mass μ hf).trans (hc.trans ?_)
  norm_num
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]

private theorem factor_bound {t : ℝ} (ht : 2 ≤ t) :
    1-2/t ≤ Real.sqrt ((1-1/t)^2 / (1+1/t)) := by
  have ht0 : 0 < t := by linarith
  have hz : 0 ≤ 1 - 2/t := sub_nonneg.mpr ((div_le_one ht0).mpr ht)
  have hu : 0 ≤ 1 - 1/t := sub_nonneg.mpr ((div_le_one ht0).mpr (by linarith))
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hu]
  apply (le_div_iff₀ (by positivity)).mpr
  have hh : Real.sqrt (1+1/t) ≤ 1+1/t :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [show 0 ≤ 1/t by positivity]⟩
  apply (mul_le_mul_of_nonneg_left hh hz).trans
  field_simp
  linarith

private theorem band_bound {t : ℝ} (ht : 2 ≤ t) :
    2*Real.sqrt ((2*t-1)/t^3) ≤ 3/t := by
  have ht0 : 0 < t := by linarith
  rw [show 3/t = 2*(3/(2*t)) by ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  field_simp
  linarith

/-- Exact specification of the integer square-root comparison. -/
theorem threshold {t a : ℕ} (ht : 0 < t) (hb : 0 < count t) :
    a ≤ Nat.sqrt (t^7 / count t) ↔
    (a:ℝ) ≤ t / Real.sqrt (IntegerSeries.coefficient t) := by
  have hz : 0 < IntegerSeries.coefficient t := by rw [count_eq ht]; positivity
  rw [Nat.le_sqrt', Nat.le_div_iff_mul_le hb, le_div_iff₀ (Real.sqrt_pos.mpr hz)]
  rw [← sq_le_sq₀ (by positivity : 0 ≤ (a:ℝ) * Real.sqrt (IntegerSeries.coefficient t))
    (by positivity : 0 ≤ (t:ℝ)), mul_pow, Real.sq_sqrt hz.le, count_eq ht]
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (t:ℝ)^5), ← pow_add]
  norm_cast

/-- The scan yields an integer at distance at most six from t times the answer. -/
theorem cut_bounds {t : ℕ} (ht : 2 ≤ t) :
    (cut t:ℝ) - 6 ≤ (t:ℝ)*rulerConstant ∧ (t:ℝ)*rulerConstant ≤ cut t + 4 := by
  obtain ⟨hz,hl,hu⟩ := IntegerSeries.coefficient_bounds ht
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : 0 < t := by omega
  have hT : (0:ℝ) < t := by positivity
  have hb : 0 < count t := by
    by_contra! h
    rw [count_eq ht0, Nat.eq_zero_of_le_zero h] at hz
    simp at hz
  have hcut : (cut t:ℝ) ≤ 3*t := by exact_mod_cast (min_le_left (3*t) (Nat.sqrt (t^7/count t)))
  have hq := (threshold (a := cut t) ht0 hb).mp (min_le_right ..)
  constructor
  · rw [Real.sqrt_div (by positivity : 0 ≤ (1-1/(t:ℝ))^2 / (1+1/(t:ℝ)))] at hl
    have hc : (1-2/(t:ℝ))*cut t ≤ (t:ℝ)*rulerConstant := by
      calc
        _ ≤ Real.sqrt ((1-1/(t:ℝ))^2 / (1+1/(t:ℝ))) *
            (t / Real.sqrt (IntegerSeries.coefficient t)) :=
          mul_le_mul (factor_bound ht') hq (by positivity) (Real.sqrt_nonneg _)
        _ = (t:ℝ)*(Real.sqrt ((1-1/(t:ℝ))^2 / (1+1/(t:ℝ))) /
            Real.sqrt (IntegerSeries.coefficient t)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hl hT.le
    apply le_trans _ hc
    field_simp
    linarith
  · by_cases he : cut t = 3*t
    · rw [he, Nat.cast_mul, Nat.cast_ofNat]
      nlinarith only [mul_le_mul_of_nonneg_left coarse_bound hT.le]
    have he' : cut t = Nat.sqrt (t^7/count t) := by
      unfold cut at he ⊢
      omega
    have hn : (t:ℝ) / Real.sqrt (IntegerSeries.coefficient t) < (cut t:ℝ) + 1 := by
      have h := (threshold (a := cut t + 1) ht0 hb).not.mp (by omega)
      push_cast at h
      exact lt_of_not_ge h
    have hu' := mul_le_mul_of_nonneg_left (hu.trans (add_le_add le_rfl (band_bound ht'))) hT.le
    apply hu'.trans
    rw [mul_add,mul_one_div,mul_div_cancel₀ _ hT.ne']
    linarith

end Ruler170
