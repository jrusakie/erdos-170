module

public import Ruler170.SeriesAlgorithm

/-!
# Signed digits from the three equations

Use a fixed guard in the precision request. The digit uses the approximate
output only. The interval lemma lets us certify that digit independently
when the entire widened interval belongs to one rounding cell.
-/

@[expose] public section
open Finset
noncomputable section

namespace Ruler170.Stationary.Series
variable {h v p : ℝ → ℝ}

def code (h : ℝ → ℝ) (n : ℕ) : ℤ :=
  ⌊(2:ℝ)^n * algorithm h (n+32) + 1/2⌋

def bit (h : ℝ → ℝ) (n : ℕ) : ℤ := code h (n+1) - 2*code h n

def summand (h : ℝ → ℝ) (n : ℕ) : ℝ := (bit h n : ℝ) / 2^(n+1)

def expansion (h : ℝ → ℝ) : ℝ := 2 + ∑' n, summand h n

theorem jump (h : ℝ → ℝ) (n : ℕ) : summand h n =
    (code h (n+1) : ℝ) / 2^(n+1) - (code h n : ℝ) / 2^n := by
  unfold summand bit
  push_cast
  rw [pow_succ]
  field_simp

namespace Narrow
variable (trial : Narrow h v p)
include trial

theorem guarded (n : ℕ) :
    |(2:ℝ)^n * algorithm h (n+32) - 2^n * number| < 1 / 4294967296 := by
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^n)]
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left (trial.accuracy (n+32)) (by positivity))
  rw [one_div_pow,pow_add]
  field_simp
  norm_num

theorem rounded (n : ℕ) :
    |(code h n : ℝ) - 2^n * number| < 2147483649 / 4294967296 := by
  have E := abs_lt.mp (trial.guarded n)
  have L := Int.floor_le ((2:ℝ)^n * algorithm h (n+32) + 1/2)
  have U := Int.lt_floor_add_one ((2:ℝ)^n * algorithm h (n+32) + 1/2)
  unfold code
  apply abs_lt.mpr
  constructor <;> linarith only [L,U,E]

theorem cell {n : ℕ} {a b : ℝ} {k : ℤ} (ha : a ≤ number) (hb : number ≤ b)
    (lo : (k : ℝ) - 1/2 + 1/4294967296 ≤ 2^n * a)
    (hi : 2^n * b ≤ (k : ℝ) + 1/2 - 1/4294967296) : code h n = k := by
  have E := abs_lt.mp (trial.guarded n)
  have L := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (2:ℝ)^n)
  have U := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (2:ℝ)^n)
  apply Int.floor_eq_iff.mpr
  constructor <;> linarith only [lo,hi,L,U,E]

theorem start_code : code h 0 = 2 := by
  have H := abs_lt.mp trial.toTables.arc.enclosure.2.2.1
  apply trial.cell (a := 1.56) (b := 1.57)
  · unfold printed at H
    linarith only [H]
  · unfold printed at H
    linarith only [H]
  · norm_num
  · norm_num

theorem ternary (n : ℕ) : -1 ≤ bit h n ∧ bit h n ≤ 1 := by
  have E := abs_lt.mp (trial.rounded n)
  have F := abs_lt.mp (trial.rounded (n+1))
  rw [pow_succ] at F
  have J : (-2:ℝ) < (bit h n : ℝ) ∧ (bit h n : ℝ) < 2 := by
    unfold bit
    push_cast
    constructor <;> linarith only [E,F]
  have : -2 < bit h n ∧ bit h n < 2 := by exact_mod_cast J
  omega

theorem error (n : ℕ) : |(code h n:ℝ) / 2^n - number| <
    (2147483649 / 4294967296) / 2^n := by
  have hp : (0:ℝ) < 2^n := by positivity
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp]
  exact div_lt_div_of_pos_right (trial.rounded n) hp

theorem digits (n : ℕ) : 2 + ∑ i ∈ range n, summand h i =
    (code h n : ℝ) / 2^n := by
  simp_rw [jump]
  rw [sum_range_sub (fun k : ℕ => (code h k:ℝ) / 2^k), trial.start_code]
  norm_num

theorem series : HasSum (summand h) (number - 2) := by
  have S : Summable (fun n => (code h n:ℝ) / 2^n - number) := by
    have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_left (2147483649 / 4294967296)
    apply hg.of_norm_bounded
    intro n
    rw [Real.norm_eq_abs,one_div_pow,← div_eq_mul_one_div]
    exact (trial.error n).le
  let e (i : ℕ) := (code h i:ℝ) / 2^i - number
  have B : Summable (fun n : ℕ => e (n+1)) :=
    S.comp_injective (fun _ _ H => Nat.add_right_cancel H)
  have J : summand h = fun n => e (n+1) - e n := by
    funext i
    rw [jump]
    simp only [e,sub_sub_sub_cancel_right]
  have C : (∑' i : ℕ, e (i+1)) - ∑' i : ℕ, e i = number - 2 := by
    rw [(show Summable e from S).tsum_eq_zero_add]
    simp [e,trial.start_code]
  rw [J,← C]
  exact B.hasSum.sub (show Summable e from S).hasSum

theorem expansion_eq : expansion h = number := by
  rw [expansion, trial.series.tsum_eq]
  ring

end Narrow
end Ruler170.Stationary.Series
#print axioms Ruler170.Stationary.Series.Narrow.expansion_eq
#print axioms Ruler170.Stationary.Series.Narrow.ternary
#print axioms Ruler170.Stationary.Series.Narrow.digits
