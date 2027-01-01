module

public import Ruler170.FastSigns

/-!
# At most one undecided numerator in any four consecutive positions

A one-sided margin on the continuous estimate gives a short interval
of uncertainty. Doubling a number in this interval up to three times
cannot bring the fractional part back to it.
-/

@[expose] public section
open SparseRulers.Reference

namespace Ruler170.Balanced

noncomputable section

theorem scaled {a : ℝ} {n : ℕ} (h : |a-rulerConstant| < (1/2:ℝ)^(n+12)) :
    |(2:ℝ)^n * a - 2^n * rulerConstant| < 1 / 4096 := by
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^n)]
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left h (by positivity))
  rw [one_div_pow,pow_add]
  field_simp
  norm_num

theorem reported {x : ℝ} {n : ℕ} {u : ℤ}
    (h : |x - 2^n*rulerConstant| < 1 / 4096) (hu : inspect x = some u) :
    u = (Arithmetic.u n:ℤ) := by
  have L := Int.floor_le x
  have H := Int.lt_floor_add_one x
  have e := abs_lt.mp h
  have t := asymmetric n
  dsimp only [inspect] at hu
  split_ifs at hu with i j
  · have E : ((⌊x⌋:ℤ):ℝ) < Arithmetic.u n + 1 ∧
        (Arithmetic.u n:ℝ) < (⌊x⌋:ℝ)+1 :=
      ⟨by linarith only [e,t,L],by linarith only [e,t,i]⟩
    have B : ⌊x⌋ < (Arithmetic.u n:ℤ)+1 ∧ (Arithmetic.u n:ℤ) < ⌊x⌋+1 := by exact_mod_cast E
    rw [Option.some.inj hu] at B
    omega
  · have E : (⌊x⌋:ℝ)+1 < Arithmetic.u n + 1 ∧
        (Arithmetic.u n:ℝ) < (⌊x⌋:ℝ)+1+1 :=
      ⟨by linarith only [e,t,j],by linarith only [e,t,H]⟩
    have B : ⌊x⌋+1 < (Arithmetic.u n:ℤ)+1 ∧ (Arithmetic.u n:ℤ) < ⌊x⌋+1+1 := by
      exact_mod_cast E
    rw [Option.some.inj hu] at B
    omega

theorem missed {x : ℝ} {n : ℕ} (h : |x - 2^n*rulerConstant| < 1 / 4096)
    (hu : inspect x = none) :
    0.491 < (2:ℝ)^n*rulerConstant - ⌊x⌋ ∧ (2:ℝ)^n*rulerConstant - ⌊x⌋ < 0.561 := by
  have e := abs_lt.mp h
  dsimp only [inspect] at hu
  split_ifs at hu with i j
  constructor <;> linarith only [e,i,j]

private theorem impossible {x : ℝ} {k l m : ℤ}
    (hm : 1 ≤ m ∧ m ≤ 4)
    (a : 0.491 < x-k ∧ x-k < 0.561)
    (b : 0.491 < 2*(m:ℝ)*x-l ∧ 2*(m:ℝ)*x-l < 0.561) : False := by
  have M : (1:ℝ) ≤ m ∧ (m:ℝ) ≤ 4 := by exact_mod_cast hm
  have E : (m:ℝ)-1 < l-2*(m:ℝ)*k ∧ (l:ℝ)-2*m*k < m := by
    constructor <;> nlinarith only [b,M,
      mul_lt_mul_of_pos_left a.1 (by linarith only [M] : 0 < (m:ℝ)),
      mul_lt_mul_of_pos_left a.2 (by linarith only [M] : 0 < (m:ℝ))]
  have H : m-1 < l-2*m*k ∧ l-2*m*k < m := by exact_mod_cast E
  omega

theorem separated {x y : ℝ} {n d : ℕ} (hd : 1 ≤ d) (he : d ≤ 3)
    (hx : |x - 2^n*rulerConstant| < 1 / 4096)
    (hy : |y - 2^(n+d)*rulerConstant| < 1 / 4096)
    (a : inspect x = none) (b : inspect y = none) : False := by
  have A := missed hx a
  have B := missed hy b
  rw [pow_add,mul_right_comm,mul_comm] at B
  have L : (1:ℤ) ≤ 2^(d-1) ∧ (2:ℤ)^(d-1) ≤ 4 := by interval_cases d <;> norm_num
  have E : (2:ℝ)^d = 2*((2:ℤ)^(d-1):ℤ) := by
    interval_cases d <;> norm_num
  rw [E] at B
  exact impossible L A B

/-- The arithmetic decision rule and a uniform bound on the skipped positions. -/
def Predicts (A : ℕ → ℝ) : Prop :=
  (∀ n k, readAt A n = some k → k = (Arithmetic.u n:ℤ)) ∧
  ∀ n d, 1 ≤ d → d ≤ 3 → readAt A n = none → readAt A (n+d) ≠ none

theorem predicts {A : ℕ → ℝ} (h : ∀ n, |A n-rulerConstant| < (1/2:ℝ)^n) :
    Predicts A := by
  refine ⟨fun n k => reported (scaled (h (n+12))),?_⟩
  intro n d hd he
  exact separated hd he (scaled (h (n+12))) (scaled (h (n+d+12)))

end
end Ruler170.Balanced
#print axioms Ruler170.Balanced.predicts
