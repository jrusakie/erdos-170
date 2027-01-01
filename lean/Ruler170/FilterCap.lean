module

public import Ruler170.FilterCenterPrice

/-! De los certificados en los extremos y el punto medio al signo para todas las inclinaciones. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real

namespace Panel
variable {p : Panel} {a x : ℝ}

theorem Bounds.mid (B : p.Bounds) (l : a ∈ Icc (0:ℝ) 0.22) (h : x ∈ Icc (0:ℝ) 1) :
    0 ≤ p.mid a x ∧ p.mid a x ≤ p.top x := by
  obtain ⟨m,n,e,f⟩ := B x h
  have K := B.nonneg h
  have A : p.K x ≤ p.top x := by
    unfold top
    apply le_mul_of_one_le_left K
    linarith only [h.1,sq_nonneg (2-2*x)]
  have o : 0 ≤ theta a := sq_nonneg _
  have g : 0 ≤ 1-theta a := by
    unfold theta
    have H := pow_le_pow_left₀ (div_nonneg l.1 (by norm_num))
      ((div_le_one (by norm_num : (0:ℝ) < 0.22)).mpr l.2) 2
    simpa [sub_nonneg] using H
  have i : 0 ≤ 2*theta a*(1-theta a) := by positivity
  have j := sq_nonneg (1-theta a)
  have k := sq_nonneg (theta a)
  have H := abs_le.mp (p.mid_err l h)
  rw [p.blend] at H
  constructor
  · linarith only [H.1,mul_nonneg j K,mul_nonneg i m,mul_le_mul_of_nonneg_left e k]
  linarith only [H.2,mul_le_mul_of_nonneg_left A j,mul_le_mul_of_nonneg_left n i,
    mul_le_mul_of_nonneg_left f k]

def current (p : Panel) (a x : ℝ) :=
  ∫ y in (0:ℝ)..2*x, exp (a*(1-y))*p.pair x y

theorem current_eq (a x : ℝ) :
    p.current a x = exp (a*(1-x))*p.mid a x := by
  rw [current,← p.mid_eq,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  simp only [← mul_assoc,← Real.exp_add]
  rw [show a*(1-x)+a*(x-y) = a*(1-y) by ring]

theorem Bounds.signs (B : p.Bounds) (l : a ∈ Icc (0:ℝ) 0.22) (h : x ∈ Icc (0:ℝ) 1) :
    0 ≤ p.current a x ∧ p.current a x ≤ 1.3*p.K x := by
  obtain ⟨L,H⟩ := B.mid l h
  have J := B.nonneg h
  have lo : 0 ≤ 2-2*x := by linarith only [h.2]
  have hi : 2-2*x ≤ 2 := by linarith only [h.1]
  have le : -0.11*(2-2*x) ≤ -(a*(1-x)) := by
    linarith only [mul_le_mul_of_nonneg_right l.2 (sub_nonneg.mpr h.2)]
  have G := (exp_floor lo hi).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr le) (by norm_num))
  rw [current_eq]
  refine ⟨mul_nonneg (exp_pos _).le L,?_⟩
  apply (mul_le_mul_of_nonneg_left (H.trans (mul_le_mul_of_nonneg_right G J))
    (exp_pos (a*(1-x))).le).trans
  rw [exp_neg]
  exact le_of_eq (by field_simp)

end Panel

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Panel.Bounds.mid
#check @Ruler170.FinitePoly.Panel.Bounds.signs
#print axioms Ruler170.FinitePoly.Panel.Bounds.mid
#print axioms Ruler170.FinitePoly.Panel.Bounds.signs
