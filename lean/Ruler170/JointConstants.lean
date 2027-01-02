module

public import Ruler170.JointRanges

/-! Cotas reales para los exponentes y los saltos en la malla ampliada. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
noncomputable section


def roof := Spectral.origin + 1416*dx
def reach := 1-2*Spectral.origin

theorem reach_bounds : reach ∈ Icc 0.789 0.790 := by
  constructor <;> norm_num [reach,Spectral.origin,dx,b₀]

theorem wide : Spectral.origin ≤ roof := by
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) dx_pos.le)

theorem short : roof - Spectral.origin < 1 := by norm_num [roof,dx,b₀]
theorem left_end : b₀ < Spectral.origin+Spectral.origin := by norm_num [Spectral.origin,dx,b₀]

theorem curve_limit : exp (8*(b₀-Spectral.origin)) ≤ 1.56 := by
  apply le_trans (exp_le_exp.mpr (show 8*(b₀-Spectral.origin) ≤ 0.441 by
    norm_num [Spectral.origin,dx,b₀]))
  have H := (abs_le.mp (Real.exp_bound (x := 0.441) (by norm_num) (n := 6) (by decide))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at H
  linarith only [H]

theorem border_limit : exp (2*b₀-4*Spectral.origin) ≤ 0.907 := by
  apply le_trans (exp_le_exp.mpr (show 2*b₀-4*Spectral.origin ≤ -0.10 by
    norm_num [Spectral.origin,dx,b₀]))
  have H := (abs_le.mp (Real.exp_bound (x := -0.10) (by norm_num) (n := 4) (by decide))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at H
  linarith only [H]

theorem far_limit : exp (4*b₀-8*Spectral.origin) ≤ 0.83 := by
  rw [show 4*b₀-8*Spectral.origin = (2*b₀-4*Spectral.origin)+(2*b₀-4*Spectral.origin) by ring,
    exp_add,← sq]
  exact (pow_le_pow_left₀ (exp_pos _).le border_limit 2).trans (by norm_num)

theorem arch_limit : cosh (2*reach) ≤ 2.54 := by
  have E := abs_le.mp (Real.exp_bound (x := 0.79) (by norm_num) (n := 8) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial] at E
  have A : exp 0.79 ≤ 2.205 := by linarith only [E.2]
  have B : exp (-0.79) ≤ 0.455 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith only [E.1]
  apply le_trans (cosh_le_cosh.mpr (show |2*reach| ≤ |2*0.79| by
    rw [abs_of_nonneg (by linarith only [reach_bounds.1]),abs_of_nonneg (by norm_num)]
    linarith only [reach_bounds.2]))
  rw [cosh_eq,two_mul,exp_add,neg_add,exp_add,← sq,← sq]
  linarith only [pow_le_pow_left₀ (exp_pos _).le A 2,pow_le_pow_left₀ (exp_pos _).le B 2]

theorem arch_square : cosh (4*reach) ≤ 11.904 := by
  rw [show 4*reach = 2*(2*reach) by ring,cosh_two_mul]
  linarith only [pow_le_pow_left₀ (cosh_pos _).le arch_limit 2,cosh_sq_sub_sinh_sq (2*reach)]

theorem lag_weight {x y : ℝ} (p : x ∈ mesh) (q : y ∈ mesh) (h : b₀ ≤ |x-y|) :
    exp (-2*(x+y-2*b₀)) ≤ 0.907 := by
  apply le_trans _ border_limit
  apply exp_le_exp.mpr
  rcases le_abs.mp h with e|e <;> linarith only [p.1,q.1,e]

theorem line_weight {x y : ℝ} (p : x ∈ mesh) (q : y ∈ mesh) (h : x+y ≤ 1) :
    cosh (2*(x-y)) ≤ 2.54 := by
  apply le_trans _ arch_limit
  apply cosh_le_cosh.mpr
  rw [abs_of_nonneg (show 0 ≤ 2*reach by linarith only [reach_bounds.1])]
  unfold reach
  exact abs_le.mpr ⟨by linarith only [p.1,h],by linarith only [q.1,h]⟩

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @curve_limit
#check @far_limit
#check @arch_square
#check @lag_weight
#check @line_weight
#print axioms curve_limit
#print axioms far_limit
#print axioms arch_square
#print axioms lag_weight
#print axioms line_weight
