module

public import Ruler170.SpillFlux

/-! Dos exponenciales de signo opuesto por la misma suma racional. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Wide

structure Bracket (x l h r s : ℝ) : Prop where
  up : exp (4*x) ∈ Icc l h
  down : exp (-4*x) ∈ Icc r s

def approx (x : ℝ) :=
  1+x+x^2/2+x^3/6+x^4/24+x^5/120+x^6/720+x^7/5040+x^8/40320+x^9/362880+x^10/3628800

theorem approx_exp {x : ℝ} (p : 0 ≤ x) (q : x ≤ 1) :
    approx x ≤ exp x ∧ exp x ≤ approx x + 0.00000003 := by
  have P := sum_le_exp_of_nonneg p 11
  have Q := Real.exp_bound' p q (n := 11) (by decide)
  have E := pow_le_one₀ p q (n := 11)
  norm_num [Finset.sum_range_succ,Nat.factorial] at P Q
  unfold approx
  constructor <;> linarith only [P,Q,E]

theorem Bracket.of_approx {x l h r s : ℝ}
    (p : 0 ≤ x) (q : x ≤ 1) (u : 0 ≤ approx x)
    (a : l ≤ (approx x)^4) (b : (approx x + 0.00000003)^4 ≤ h)
    (c : 0 ≤ r) (d : r*h ≤ 1) (e : 0 ≤ s) (g : 1 ≤ s*l) : Bracket x l h r s := by
  obtain ⟨P,Q⟩ := approx_exp p q
  have E : exp (4*x) = exp x ^ 4 := by
    rw [← Real.exp_nat_mul,Nat.cast_ofNat]
  have L : l ≤ exp (4*x) := a.trans ((pow_le_pow_left₀ u P 4).trans_eq E.symm)
  have H : exp (4*x) ≤ h := E.trans_le ((pow_le_pow_left₀ (exp_pos x).le Q 4).trans b)
  refine ⟨⟨L,H⟩,?_⟩
  rw [neg_mul,exp_neg]
  exact ⟨by rw [← one_div]; exact (le_div_iff₀ (exp_pos _)).mpr ((mul_le_mul_of_nonneg_left H c).trans d),
    (inv_le_iff_one_le_mul₀ (exp_pos _)).mpr (g.trans (mul_le_mul_of_nonneg_left L e))⟩

theorem br0 : Bracket 0 1 1 1 1 := by constructor <;> norm_num

theorem br3000 : Bracket 0.3 3.32010 3.32013 0.30119 0.30120 := by
  apply Bracket.of_approx <;> norm_num [approx]

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.Bracket.of_approx
#check @Wide.br3000
#print axioms Wide.Bracket.of_approx
#print axioms Wide.br3000
