module

public import Ruler170.ShareMirror

/-!
# Symmetric allocation of the reflected term

The integral of a reflected function equals its original integral.
Pointwise, the two weights are reciprocal. Only the longer portion
of the excess interval can have nonzero overlap.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

def charge (t : ℝ) := (Icc (0.20:ℝ) 1).indicator (fun _ ↦ (2.53:ℝ)) t

theorem charge_pos (t : ℝ) : 0 ≤ charge t := indicator_nonneg (fun _ _ ↦ by norm_num) _

theorem averaged {t c : ℝ} {a b : ℝ → ℝ} (A : Integrable a) (B : Integrable b)
    (e : ∀ x, -c * (b x + b (t-x)) ≤ a x + a (t-x)) :
    -(c * ∫ x, b x) ≤ ∫ x, a x := by
  have E := integral_mono ((B.add (B.comp_sub_left t)).const_mul (-c))
    (A.add (A.comp_sub_left t)) e
  simp only [Pi.add_apply] at E
  rw [integral_const_mul,integral_add B (B.comp_sub_left t),
    integral_add A (A.comp_sub_left t),integral_sub_left_eq_self,integral_sub_left_eq_self] at E
  linarith only [E]

theorem symmetric_pair (x y z : ℝ) (h : |z| ≤ 1.5796) :
    -2.53 * (x^2+y^2) ≤ exp z * (x*y) + exp (-z) * (y*x) := by
  have F := mul_le_mul_of_nonneg_right (reflected h) (add_nonneg (sq_nonneg x) (sq_nonneg y))
  have L := mul_nonneg (cosh_pos z).le (sq_nonneg (x+y))
  rw [cosh_eq] at F L
  linarith only [F,L]

theorem reflected_cost {t : ℝ} (h : t ≤ 1) (f : ℝ → ℝ)
    (supp : ∀ x, f x ≠ 0 → 0.105103 ≤ x) (x : ℝ) :
    -charge t * (f x ^ 2 + f (t-x) ^ 2) ≤
    exp (2*(x-(t-x))) * (f x*f (t-x)) +
    exp (2*((t-x)-(t-(t-x)))) * (f (t-x)*f (t-(t-x))) := by
  rw [sub_sub_cancel,show 2*((t-x)-x) = -(2*(x-(t-x))) by ring]
  have z : -charge t * (f x ^ 2 + f (t-x) ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (charge_pos _))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  by_cases a : f x = 0
  · simp only [a,zero_mul,mul_zero,add_zero]
    simpa only [a] using z
  by_cases b : f (t-x) = 0
  · simp only [b,zero_mul,mul_zero,add_zero]
    simpa only [b] using z
  have L := supp x a
  have R := supp (t-x) b
  have C : t ∈ Icc (0.20:ℝ) 1 := ⟨by linarith only [L,R],h⟩
  rw [charge,indicator_of_mem C]
  exact symmetric_pair _ _ _ (abs_le.mpr ⟨by linarith only [L,h],by linarith only [R,h]⟩)

end Ruler170.Shares
#print axioms Ruler170.Shares.reflected_cost
