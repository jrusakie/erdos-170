module

public import Ruler170.StripTest

/-! Cálculo entero de los momentos del polinomio, sin división redondeada. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter Finset
open scoped Topology
namespace Strip

structure Ratio where
  num : ℤ
  den : ℤ

def total : List ℤ → ℕ → Ratio
  | [],_ => ⟨0,1⟩
  | a::p,j =>
    let q := total p (j+1)
    ⟨a*q.den + (j+1:ℤ)*q.num, (j+1:ℤ)*q.den⟩

theorem total_den (p : List ℤ) (j : ℕ) : 0 < ((total p j).den:ℝ) := by
  induction p generalizing j with
  | nil => norm_num [total]
  | cons a p ih =>
    simp only [total,Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_one]
    exact mul_pos (by positivity) (ih _)

theorem one_power (j : ℕ) : (∫ x in (0:ℝ)..1, x^j) = 1/(j+1:ℝ) := by
  rw [integral_pow]
  simp

theorem total_value (p : List ℤ) (j : ℕ) :
    (∫ x in (0:ℝ)..1, eval p x*x^j) = (total p j).num / ((total p j).den:ℝ) := by
  induction p generalizing j with
  | nil => simp [total,eval]
  | cons a p ih =>
    have H (x : ℝ) : eval (a::p) x*x^j = a*x^j+eval p x*x^(j+1) := by
      rw [eval,pow_succ];ring
    have Q := eval_cont p
    have d := total_den p (j+1)
    simp only [H]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_const_mul,
      one_power,ih]
    simp only [total,Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_one]
    field_simp

def moment (p : Panel) (j : ℕ) : Ratio :=
  let q := total p.main j
  ⟨2*q.num,p.d*q.den⟩

theorem moment_spec {p : Panel} (s : p.Sound) (j : ℕ) :
    0 < ((moment p j).den:ℝ) ∧ p.ordinary j = (moment p j).num / ((moment p j).den:ℝ) := by
  simp only [moment,Int.cast_mul,Int.cast_ofNat]
  refine ⟨mul_pos s.dpos (total_den p.main j),?_⟩
  simp only [Panel.ordinary,Panel.P,div_mul_eq_mul_div]
  rw [intervalIntegral.integral_div,total_value]
  ring

end Strip

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Strip.total_value
#check @Ruler170.FinitePoly.Strip.moment_spec
#print axioms Ruler170.FinitePoly.Strip.total_value
#print axioms Ruler170.FinitePoly.Strip.moment_spec
