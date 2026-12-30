module

public import Ruler170.WeightDouble

/-!
# A series of nonnegative rational corrections

No analytic data or tables are needed to define the terms.
-/

@[expose] public section
open Real MeasureTheory Set
open Finset (range)
namespace Ruler170.Weights

def rebate (n : ℕ) := 4*minimum (2^n) - minimum (2^(n+1))
def term (n : ℕ) : ℚ := (rebate n:ℚ)/4^(n+1)
noncomputable def answer := 2 - ∑' n, (term n:ℝ)

theorem one : minimum 1 = 2 := by
  refine le_antisymm (by simpa using cap 1) ?_
  obtain ⟨u,T,E⟩ := attained 1
  have H := T.2 0 (Finset.mem_range.mpr zero_lt_one)
  simp [tally,pairs] at H
  rw [← E,cost,total,Finset.sum_range_one]
  have a : 0 < u.1.val := Nat.pos_of_ne_zero (fun e ↦ by simp [e] at H)
  have b : 0 < tail u 0 := Nat.pos_of_ne_zero (fun e ↦ by simp [e] at H)
  omega

theorem jump (n : ℕ) :
    (term n:ℝ) = (fraction (2^n):ℝ) - (fraction (2^(n+1)):ℝ) := by
  have H : minimum (2^(n+1)) ≤ 4*minimum (2^n) := by
    rw [pow_succ']
    exact minimum_double (by positivity)
  rw [term,rebate,Rat.cast_div,Rat.cast_natCast,Nat.cast_sub H,fraction,fraction]
  push_cast
  have sq (j : ℕ) : ((2:ℝ)^j)^2 = 4^j := by
    rw [← pow_mul,mul_comm j 2,pow_mul,show (2:ℝ)^2=4 by norm_num]
  rw [sq n,sq (n+1),pow_succ (4:ℝ) n]
  field_simp

theorem cancel (n : ℕ) :
    2 - ∑ i ∈ range n, (term i:ℝ) = (fraction (2^n):ℝ) := by
  induction n with
  | zero => norm_num [fraction,one]
  | succ n ih =>
    rw [Finset.sum_range_succ,← sub_sub,ih,jump]
    ring

variable {c : ℝ} (H : Lower c) (E : Reached c)
include H E

theorem remainder (n : ℕ) :
    0 ≤ (2 - ∑ i ∈ range n, (term i:ℝ)) - c ∧
    (2 - ∑ i ∈ range n, (term i:ℝ)) - c < 4/2^n := by
  rw [cancel]
  obtain ⟨l,u⟩ := enclosure (by positivity : 0 < 2^n) H E
  push_cast at l
  exact ⟨sub_nonneg.mpr u,by linarith only [l]⟩

theorem series : HasSum (fun n ↦ (term n:ℝ)) (2-c) := by
  let e (i : ℕ) := (fraction (2^i):ℝ) - c
  have B : Summable e := by
    have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_left 4
    apply hg.of_norm_bounded
    intro n
    have A := remainder H E n
    rw [cancel] at A
    rw [Real.norm_eq_abs,abs_of_nonneg A.1,one_div_pow,← div_eq_mul_one_div]
    exact A.2.le
  have J : (fun n ↦ (term n:ℝ)) = fun n ↦ e n - e (n+1) := by
    funext n
    rw [jump]
    simp only [e,sub_sub_sub_cancel_right]
  have D : (∑' i : ℕ, e i) - ∑' i : ℕ, e (i+1) = 2 - c := by
    rw [B.tsum_eq_zero_add]
    simp [e,fraction,one]
  rw [J,← D]
  exact B.hasSum.sub (B.comp_injective (fun _ _ h ↦ Nat.add_right_cancel h)).hasSum

theorem answer_eq : answer = c := by
  rw [answer,(series H E).tsum_eq]
  ring

end Ruler170.Weights
#print axioms Ruler170.Weights.term
#print axioms Ruler170.Weights.answer_eq
#print axioms Ruler170.Weights.remainder
