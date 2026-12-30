module

public import Ruler170.RapidMajorant

/-! El punto medio se calcula por división entera. Se exige divisibilidad de
la longitud en cada celda, de forma explícita. -/

@[expose] public section
open Real Set
namespace Ruler170.Rapid.Control
open Enclose Jets

theorem stuck (n : ℕ) : fits [-1,2] 2 n 0 1 = false := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [fits,ite_eq_right (by decide +kernel)]
    change (fits [-1,2] 2 n 0 0 && fits [-1,2] 2 n 0 1) = false
    rw [ih,Bool.and_false]

theorem obstruction (n : ℕ) :
    (∀ x ∈ Icc (0:ℝ) 1, |Enclose.eval [-1,2] x| ≤ 1) ∧
    inspect n [(0,[-1,2])] 0 1 2 = false ∧
    inspect 1 [(0,[-2,2])] 0 2 4 = true := by
  refine ⟨?_,?_,by decide +kernel⟩
  · intro x hx
    simp only [Enclose.eval,Int.cast_neg,Int.cast_one,Int.cast_ofNat,mul_zero,add_zero]
    rw [abs_le]
    constructor <;> linarith only [hx.1,hx.2]
  change (fits [-1,2] 2 n 0 1 && _) = false
  rw [stuck,Bool.false_and]

theorem leaves (p : Row) (z : ℤ) (n : ℕ) (l w : ℤ) (hw : 0 ≤ w)
    (test : ∀ j ∈ Icc l (l+2^n*w), radius w (translate j p) ≤ z) :
    fits p z n l (l+2^n*w) = true := by
  induction n generalizing l with
  | zero =>
    rw [fits,decide_eq_true_eq,pow_zero,one_mul,add_sub_cancel_left]
    exact test l ⟨le_rfl,by rw [pow_zero,one_mul]; omega⟩
  | succ n ih =>
    have H : 0 ≤ (2:ℤ)^n*w := by positivity
    have e : l+2^(n+1)*w = (l+2^n*w)+2^n*w := by rw [pow_succ]; ring
    have m : (l+(l+2^(n+1)*w))/2 = l+2^n*w := by rw [e]; omega
    rw [fits]
    split
    · rfl
    simp only [m,Bool.and_eq_true]
    constructor
    · apply ih
      intro j hj
      exact test j ⟨hj.1,by rw [e]; exact hj.2.trans (le_add_of_nonneg_right H)⟩
    rw [e]
    apply ih
    intro j hj
    exact test j ⟨(le_add_of_nonneg_right H).trans hj.1,by rw [e]; exact hj.2⟩

theorem zero_radius (p : Row) : (radius 0 p:ℝ) = |Enclose.eval p 0| := by
  cases p <;> simp [radius,Enclose.eval]

theorem fits_of_bound {p : Row} {z : ℤ} {n d : ℕ} {l r : ℤ} {M u Z : ℝ}
    (len : p.length ≤ d+1) (scale : (2:ℤ)^n ∣ r-l) (order : l ≤ r)
    (m : 0 < M) (small : 0 ≤ u) (big : u < 1)
    (ratio : 4*(d:ℝ)^2 ≤ u*2^n) (margin : M ≤ (1-u)*Z)
    (floorZ : ∀ k : ℤ, (k:ℝ) ≤ Z → k ≤ z)
    (bound : ∀ y ∈ Icc (l:ℝ) r, |Enclose.eval p y| ≤ M) :
    fits p z n l r = true := by
  obtain ⟨w,e⟩ := scale
  have E : l+2^n*w = r := by omega
  have W : 0 ≤ w := nonneg_of_mul_nonneg_right (by rw [← e]; omega)
    (by positivity : 0 < (2:ℤ)^n)
  have pay {k : ℤ} (h : (1-u)*(k:ℝ) ≤ M) : k ≤ z :=
    floorZ k ((mul_le_mul_iff_right₀ (sub_pos.mpr big)).mp (h.trans margin))
  rw [← E]
  apply leaves _ _ _ _ _ W
  rw [E]
  intro j hj
  apply pay
  rcases order.eq_or_lt with q|q
  · have H : w = 0 := by
      have I : 2^n*w = (0:ℤ) := by omega
      exact (mul_eq_zero.mp I).resolve_left (by positivity)
    rw [H,zero_radius,translate_ok,add_zero]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans
      (bound (j:ℝ) ⟨by exact_mod_cast hj.1,by exact_mod_cast hj.2⟩)
  have A : (l:ℝ) ≤ j := by exact_mod_cast hj.1
  have B : (j:ℝ) ≤ r := by exact_mod_cast hj.2
  have C : (l:ℝ) < r := by exact_mod_cast q
  have F : (r:ℝ)-l = 2^n*(w:ℝ) := by exact_mod_cast e
  have J : (translate j p).length ≤ d+1 := by rw [translate_len]; exact len
  have J' := (degree_row (translate j p)).trans (show (translate j p).length - 1 ≤ d by omega)
  rw [← row_cost _ _ d J]
  refine covered J' (L:=(l:ℝ)-j) (R:=(r:ℝ)-j)
    ⟨sub_nonpos.mpr A,sub_nonneg.mpr B⟩ (sub_lt_sub_right C _) (by exact_mod_cast W)
    m small big ?_ ?_
  · rw [sub_sub_sub_cancel_right,F,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ratio (by exact_mod_cast W)
  intro x hx
  rw [evaluate,translate_ok]
  exact bound _ ⟨by linarith only [hx.1],by linarith only [hx.2]⟩

end Ruler170.Rapid.Control
#print axioms Ruler170.Rapid.Control.obstruction
#print axioms Ruler170.Rapid.Control.fits_of_bound
