module

public import Ruler170.LawGain

/-! Coste exponencial para cuadrados pares en un soporte corto. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Law
open Wide.Kink

theorem short_cosh {x : ℝ} (a : |x| ≤ 0.105) : cosh (4*x) ≤ 1.09 := by
  have B : Wide.Bracket 0.105 1.5219 1.5221 0.6569 0.6572 := by
    apply Wide.Bracket.of_approx <;> norm_num [Wide.approx]
  have C : |4*x| ≤ |4*(0.105:ℝ)| := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.105)]
    exact mul_le_mul_of_nonneg_left a (abs_nonneg _)
  apply (cosh_le_cosh.mpr C).trans
  rw [cosh_eq,← neg_mul]
  linarith only [B.up.2,B.down.2]

def swing (a b x : ℝ) := a*exp (-2*x)-b*exp (2*x)
def bill (a b : ℝ) := 1.09*(a^2+b^2)-2*a*b

theorem swing_sq (a b x : ℝ) :
    swing a b x ^ 2 = a^2*exp (-4*x)+b^2*exp (4*x)-2*a*b := by
  have I : exp (-2*x)*exp (2*x) = 1 := by rw [← exp_add]; ring_nf; rw [exp_zero]
  have A : exp (-4*x) = exp (-2*x)^2 := by rw [sq,← exp_add]; congr 1; ring
  have B : exp (4*x) = exp (2*x)^2 := by rw [sq,← exp_add]; congr 1; ring
  rw [swing,A,B]
  linear_combination -2*a*b*I

theorem swing_cost (a b : ℝ) {x : ℝ} (h : |x| ≤ 0.105) :
    swing a b x ^ 2 + swing a b (-x) ^ 2 ≤ 2*bill a b := by
  have C := mul_le_mul_of_nonneg_right (short_cosh h) (add_nonneg (sq_nonneg a) (sq_nonneg b))
  rw [cosh_eq,← neg_mul] at C
  rw [swing_sq,swing_sq,neg_mul_neg,mul_neg,← neg_mul,bill]
  linarith only [C]

structure Local (f : ℝ → ℝ) : Prop where
  regular : Signal f
  short : ∀ x, 0.105 ≤ |x| → f x = 0
  parity : ∀ᵐ x, f (-x)^2 = f x^2

variable {f : ℝ → ℝ}

def sway (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) := swing a b x * f x

theorem Local.signal (m : Local f) (a b : ℝ) : Signal (sway a b f) := by
  have E : sway a b f = fun x ↦ (Icc (-0.105:ℝ) 0.105).indicator (swing a b) x * f x := by
    funext x
    by_cases h : x ∈ Icc (-0.105:ℝ) 0.105
    · rw [indicator_of_mem h]; rfl
    have H : 0.105 ≤ |x| := le_of_not_gt fun q ↦ h (abs_le.mp q.le)
    rw [sway,m.short x H,mul_zero,mul_zero]
  rw [E]
  exact times (restricted (by unfold swing; fun_prop)) m.regular.good

theorem Local.cost (m : Local f) (a b : ℝ) :
    Spectral.weight (sway a b f) ≤ bill a b * Spectral.weight f := by
  have I := (m.signal a b).regular.second
  have J := m.regular.regular.second.const_mul (2*bill a b)
  have E := integral_mono_ae (I.add I.comp_neg) J (by
    filter_upwards [m.parity] with x hx
    change sway a b f x ^ 2 + sway a b f (-x) ^ 2 ≤ 2 * bill a b * f x ^ 2
    rw [sway,sway,mul_pow,mul_pow,hx,← add_mul]
    rcases le_total 0.105 |x| with l|l
    · rw [m.short x l]; simp
    exact mul_le_mul_of_nonneg_right (swing_cost a b l) (sq_nonneg _))
  simp only [Pi.add_apply] at E
  rw [integral_add I I.comp_neg,integral_neg_eq_self (fun x ↦ sway a b f x ^ 2) volume,
    integral_const_mul] at E
  unfold Spectral.weight
  linarith only [E]

end Law

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Law.short_cosh
#check @Law.swing_cost
#check @Law.Local.signal
#check @Law.Local.cost
#print axioms Law.short_cosh
#print axioms Law.swing_cost
#print axioms Law.Local.signal
#print axioms Law.Local.cost
