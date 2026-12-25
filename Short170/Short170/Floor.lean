module

public import Short170.DirectBound
public import Short170.Limit

/-! # Passing to the limit along multiples of the number of grid intervals -/
@[expose] public section
open Finset Filter Short170
open scoped Topology
namespace Erdos170
open Ruler170

theorem finite_floor (N : ℕ) {t : ℕ} (ht : 2 ≤ t) :
    t^5*(t-1)^3*(N/(t^3-t)) ≤ (F N)^2*count t := by
  obtain ⟨A,hA,h⟩ := minimizer N
  rw [← h]
  exact FiniteBound.direct ht hA

theorem limit_floor {c : ℝ} (hc : Tendsto (fun n ↦ (F n:ℝ)/Real.sqrt n) atTop (𝓝 c))
    {t : ℕ} (ht : 2 ≤ t) :
    (1-1/(t:ℝ))^2/(1+1/(t:ℝ)) ≤ ((count t:ℝ)/(t:ℝ)^5) * c^2 := by
  let s := t^3-t
  have ht0 : 0 < t := by omega
  have ht' : 1 < (t:ℝ) := by exact_mod_cast (show 1<t by omega)
  have ht'' : 0 < (t:ℝ) := by linarith
  have ht3 : t < t^3 := by
    have := Nat.mul_lt_mul_of_pos_right (show 1<t^2 by nlinarith) ht0
    simpa only [one_mul,←pow_succ] using this
  have hs : 0<s := Nat.sub_pos_of_lt ht3
  have hh : (s:ℝ)=(t:ℝ)^3-t := by simp [s,Nat.cast_sub ht3.le]
  have hs0 : 0<(s:ℝ) := by positivity
  have hz : Tendsto (fun n : ℕ ↦ n*s) atTop atTop :=
    tendsto_atTop_mono (f:=fun n : ℕ ↦ n) (fun n ↦ Nat.le_mul_of_pos_right n hs) tendsto_id
  have hcm := ((hc.comp hz).pow 2).mul_const (count t:ℝ)
  have hh' : (t:ℝ)^5*(t-1:ℝ)^3/s ≤ c^2*(count t:ℝ) := by
    apply ge_of_tendsto hcm
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply,div_pow]
    rw [Real.sq_sqrt (Nat.cast_nonneg _),Nat.cast_mul]
    have hn' : 0 < (n:ℝ) := by positivity
    have f := finite_floor (n*s) ht
    change t^5*(t-1)^3*(n*s/s) ≤ _ at f
    rw [Nat.mul_div_cancel _ hs] at f
    have g : (t:ℝ)^5*((t:ℝ)-1)^3*n ≤ (F (n*s):ℝ)^2*count t := by
      rw [←Nat.cast_one (R:=ℝ),←Nat.cast_sub ht0]
      exact_mod_cast f
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff₀ hs0 (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right g hs0.le]
  calc
    _ = ((t:ℝ)^5*((t:ℝ)-1)^3/s)/(t:ℝ)^5 := by
      rw [hh,show (t:ℝ)^3-t=t*((t:ℝ)-1)*(t+1) by ring]
      have hp : (0:ℝ)<t-1 := by linarith
      field_simp
    _ ≤ _ := by
      apply (div_le_div_of_nonneg_right hh' (show 0 ≤ (t:ℝ)^5 by positivity)).trans_eq
      ring

end Erdos170
namespace Short170
open Erdos170 Ruler170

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

/-- The factor on the left is positive. This also supplies nonvanishing
    without searching for a grid vector. -/
theorem score_positive {t : ℕ} (ht : 2 ≤ t) : 0 < count t := by
  have h := limit_floor (c:=C) convergence ht
  have h1 : (1:ℝ) < t := by exact_mod_cast (show 1<t by omega)
  have ht0 : (0:ℝ)<t := by linarith
  have hu : 0 < 1-1/(t:ℝ) := sub_pos.mpr ((div_lt_one ht0).mpr h1)
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,zero_div,zero_mul] at h
  exact (not_lt_of_ge h) (by positivity)

/-- Use the finite all-ruler inequality to control the integer root. -/
theorem below {t : ℕ} (ht : 2 ≤ t) :
    (cut t:ℝ) - 6 ≤ (t:ℝ)*C := by
  have hT : (2:ℝ)≤t := by exact_mod_cast ht
  have ht0 : (0:ℝ)<t := by linarith
  let z := (count t:ℝ)/(t:ℝ)^5
  have hZ : 0 ≤ z := by dsimp [z]; positivity
  have hl : 1-2/(t:ℝ) ≤ Real.sqrt z*C := by
    apply (factor_bound hT).trans
    have hu := Real.sqrt_le_sqrt (limit_floor (c:=C) convergence ht)
    rwa [Real.sqrt_mul hZ,Real.sqrt_sq nonnegative] at hu
  have hq : (cut t:ℝ)*Real.sqrt z ≤ t := by
    have h : (cut t)^2 * count t ≤ t^7 :=
      (Nat.le_div_iff_mul_le (score_positive ht)).mp
        (Nat.le_sqrt'.mp (show cut t ≤ Nat.sqrt (t^7/count t) from min_le_right ..))
    rw [← sq_le_sq₀ (by positivity) ht0.le, mul_pow,Real.sq_sqrt hZ]
    dsimp [z]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (t:ℝ)^5),← pow_add]
    exact_mod_cast h
  have hcut : (cut t:ℝ) ≤ 3*t :=
    by exact_mod_cast (min_le_left (3*t) (Nat.sqrt (t^7/count t)))
  calc
    _ ≤ (cut t:ℝ)*(1-2/(t:ℝ)) := by field_simp; linarith
    _ ≤ (cut t:ℝ)*(Real.sqrt z*C) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := mul_assoc _ _ _ |>.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hq nonnegative

end Short170
