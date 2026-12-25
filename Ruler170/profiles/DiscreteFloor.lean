module

public import Profiles.DirectBound
public import FormalConjectures.ErdosProblems.«170»

/-! # Passing to the limit along multiples of the number of grid intervals -/
@[expose] public section
open Finset Filter SparseRulers
open scoped Topology
namespace Erdos170
open Ruler170

theorem finite_floor (N : ℕ) {t : ℕ} (ht : 2 ≤ t) :
    t^5*(t-1)^3*(N/(t^3-t)) ≤ (F N)^2*count t := by
  obtain ⟨A,hA,h⟩ := Reference.minimizer N
  rw [minimum_eq,← h]
  exact FiniteBound.direct ht hA

theorem limit_floor {c : ℝ} (hc : Tendsto (fun n ↦ (F n:ℝ)/Real.sqrt n) atTop (𝓝 c))
    {t : ℕ} (ht : 2 ≤ t) :
    (1-1/(t:ℝ))^2/(1+1/(t:ℝ)) ≤ IntegerSeries.coefficient t * c^2 := by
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
  rw [count_eq ht0]
  calc
    _ = ((t:ℝ)^5*((t:ℝ)-1)^3/s)/(t:ℝ)^5 := by
      rw [hh,show (t:ℝ)^3-t=t*((t:ℝ)-1)*(t+1) by ring]
      have hp : (0:ℝ)<t-1 := by linarith
      field_simp
    _ ≤ _ := by
      apply (div_le_div_of_nonneg_right hh' (show 0 ≤ (t:ℝ)^5 by positivity)).trans_eq
      ring

end Erdos170
#print axioms Erdos170.finite_floor
#print axioms Erdos170.limit_floor
