module

public import Ruler170.LowerGrid
public import Ruler170.FinitePairs

/-!
# An asymmetric rounding bound and the first seven signed digits

The preceding one-sided grid improvement shortens the upper error
from a constant to 15/t before taking the integer part. The other
side uses the original endpoint estimate.
-/

@[expose] public section
open SparseRulers SparseRulers.Reference
noncomputable section

namespace Ruler170.Balanced

theorem upper_sq : rulerConstant^2 < 2.4373 := by
  have H := Erdos170.erdos170.quintic.2.2.2
  rwa [Erdos170.erdos170.answer,value_eq] at H

theorem rough : rulerConstant < 1.5612 := by nlinarith only [upper_sq]

private theorem inverse_control {a c x : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hx : 0 ≤ x) (hu : x ≤ 1/4) (h : 1-x ≤ a*c^2) :
    1 / Real.sqrt a ≤ (1+x)*c := by
  have F : 1 ≤ (1+x)^2 * (1-x) := by
    have H : 0 ≤ 1-x-x^2 := by nlinarith only [hu,hx]
    nlinarith only [mul_nonneg hx H]
  have E := F.trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  apply (div_le_iff₀ (Real.sqrt_pos.mpr ha)).mpr
  apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
  rw [one_pow,mul_pow,Real.sq_sqrt ha.le,mul_pow]
  linarith only [E]

theorem real_cut {t : ℕ} (ht : 48 ≤ t) :
    (t:ℝ)*rulerConstant-17/6 < t/Real.sqrt (IntegerSeries.coefficient t) ∧
    (t:ℝ)/Real.sqrt (IntegerSeries.coefficient t) < t*rulerConstant+15/t := by
  have H : 2 ≤ t := by omega
  have ht' : (48:ℝ) ≤ t := by exact_mod_cast ht
  have T : (0:ℝ) < t := by linarith only [ht']
  obtain ⟨ha,_,hb⟩ := IntegerSeries.coefficient_bounds H
  constructor
  · have E : 2*(t:ℝ)*Real.sqrt ((2*(t:ℝ)-1)/(t:ℝ)^3) < 17/6 := by
      rw [mul_comm,← lt_div_iff₀ (by positivity : 0 < 2*(t:ℝ))]
      rw [Real.sqrt_lt' (by positivity)]
      field_simp
      linarith only [ht']
    have B := mul_le_mul_of_nonneg_left hb T.le
    rw [← mul_one_div (t:ℝ)]
    linarith only [E,B]
  let x := 9/(t:ℝ)^2
  have X : x ≤ 1/4 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<(t:ℝ)^2)).mpr
    nlinarith only [ht']
  have Y : 1-x ≤ IntegerSeries.coefficient t*rulerConstant^2 := by
    have q := quadratic H
    have U := mul_le_mul_of_nonneg_left upper_sq.le
      (show (0:ℝ) ≤ 3/(t:ℝ)^2 by positivity)
    unfold x
    field_simp at q U ⊢
    linarith only [q,U]
  have D := inverse_control ha (zero_lt_one.trans_le one_le_rulerConstant)
    (by unfold x; positivity) X Y
  rw [← mul_one_div (t:ℝ)]
  apply (mul_le_mul_of_nonneg_left D T.le).trans_lt
  unfold x
  field_simp
  linarith only [rough]

theorem cut_interval {t : ℕ} (ht : 48 ≤ t) :
    (t:ℝ)*rulerConstant-17/6 < (cut t:ℝ)+1 ∧
    (cut t:ℝ) < t*rulerConstant+15/t := by
  have ht' : 0 < t := by omega
  have pos : 0 < count t := by
    have H := (IntegerSeries.coefficient_bounds (by omega : 2 ≤ t)).1
    by_contra! h
    rw [count_eq ht',Nat.eq_zero_of_le_zero h] at H
    simp at H
  have e := real_cut ht
  constructor
  · by_cases eq : cut t = 3*t
    · rw [eq,Nat.cast_mul,Nat.cast_ofNat]
      linarith only [mul_le_mul_of_nonneg_left rough.le (Nat.cast_nonneg (α := ℝ) t),
        Nat.cast_nonneg (α := ℝ) t]
    apply e.1.trans
    by_contra! h
    have H : cut t + 1 ≤ Nat.sqrt (t^7/count t) :=
      (threshold ht' pos).mpr (by push_cast; exact h)
    unfold cut at H eq
    omega
  exact ((threshold ht' pos).mp (min_le_right ..)).trans_lt e.2

theorem asymmetric (n : ℕ) :
    (Arithmetic.u n:ℝ)-2^n*rulerConstant < 389/768 ∧
    (2:ℝ)^n*rulerConstant-Arithmetic.u n < 161/288 := by
  rw [Arithmetic.u_eq]
  have ht : 48 ≤ scale n := by
    have : 0 < (2:ℕ)^n := by positivity
    unfold scale
    omega
  have h : (48:ℝ) ≤ scale n := by exact_mod_cast ht
  have w : (15:ℝ)/scale n ≤ 15/48 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h
  obtain ⟨L,U⟩ := cut_interval ht
  have hs : (scale n:ℝ) = 48*2^n := by simp [scale]
  have u := U.trans_le (add_le_add_right w _)
  rw [hs] at u L
  have a : (48:ℝ)*numerator n ≤ cut (scale n) + (24:ℝ) := by
    exact_mod_cast (show 48*numerator n ≤ cut (scale n) + 24 by unfold numerator; omega)
  have b : (cut (scale n):ℝ) ≤ 48*numerator n + 23 := by
    exact_mod_cast (show cut (scale n) ≤ 48*numerator n + 23 by unfold numerator; omega)
  constructor <;> linarith only [L,u,a,b]

theorem third : Arithmetic.u 3 = 12 := by
  obtain ⟨u,v⟩ := asymmetric 3
  have a : (Arithmetic.u 3:ℝ) < 13 := by linarith only [u,rough]
  have b : (11:ℝ) < Arithmetic.u 3 := by linarith only [v,Harmonic.lower]
  have h : Arithmetic.u 3 < 13 ∧ 11 < Arithmetic.u 3 := by exact_mod_cast And.intro a b
  omega

theorem seven :
    Arithmetic.u 0 = 2 ∧ Arithmetic.u 1 = 3 ∧ Arithmetic.u 2 = 6 ∧ Arithmetic.u 3 = 12 ∧
    Arithmetic.u 4 = 25 ∧ Arithmetic.u 5 = 50 ∧ Arithmetic.u 6 = 100 ∧ Arithmetic.u 7 = 200 ∧
    Arithmetic.delta 0 = -1 ∧ Arithmetic.delta 1 = 0 ∧ Arithmetic.delta 2 = 0 ∧
    Arithmetic.delta 3 = 1 ∧ Arithmetic.delta 4 = 0 ∧ Arithmetic.delta 5 = 0 ∧
    Arithmetic.delta 6 = 0 := by
  have a := (Arithmetic.u_eq 0).trans Harmonic.head
  have b : Arithmetic.u 1 = 3 := by
    apply Regroup.individual
    apply abs_lt.mpr
    constructor <;> norm_num <;> linarith only [Harmonic.lower,rough]
  have c : Arithmetic.u 2 = 6 := by
    apply Regroup.individual
    apply abs_lt.mpr
    constructor <;> norm_num <;> linarith only [Harmonic.lower,rough]
  obtain ⟨e,f,g,h,_,v⟩ := Regroup.six_blocks
  refine ⟨a,b,c,third,e,f,g,h,?_,?_,?_,?_,v⟩ <;>
    simp only [Arithmetic.delta,show (0:ℕ)+1 = 1 from rfl,show (1:ℕ)+1 = 2 from rfl,
      show (2:ℕ)+1 = 3 from rfl,show (3:ℕ)+1 = 4 from rfl,a,b,c,third,e] <;> norm_num

end Ruler170.Balanced
#print axioms Ruler170.Balanced.seven
