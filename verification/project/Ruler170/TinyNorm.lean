module

public import Ruler170.TinyOutside
public import Ruler170.StripBlocks

/-! Normas cuadráticas de las combinaciones de las derivadas del perfil límite. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter Finset
open scoped Topology
open Strip
namespace Tiny

def terms : ℕ → List ℤ
  | 0 => baseQ.main
  | j+1 => FinitePoly.deriv (terms j).tail 1

def Q (j : ℕ) (x : ℝ) := eval (terms j) x / 10000

theorem Q_cont (j : ℕ) : Continuous (Q j) := (eval_cont _).div_const _

theorem Q_D (j : ℕ) (x : ℝ) : HasDerivAt (Q j) (Q (j+1) x) x := by
  apply HasDerivAt.div_const
  rw [terms]
  cases terms j with
  | nil => simpa [FinitePoly.deriv,eval] using hasDerivAt_const x (0:ℝ)
  | cons a p => exact FinitePoly.eval_D p a x

theorem profile_eq : baseQ.profile = Q 0 := by
  funext t
  change eval (terms 0) t / ((10000:ℤ):ℝ) = _
  rw [Int.cast_ofNat]
  rfl

def checkEnergy (p : List ℤ) (d k : ℤ) :=
  let m := total (prod p p) 0
  decide (0 < d ∧ m.num ≤ k * (d^2 * m.den))

theorem energy_of {p : List ℤ} {d k : ℤ} (h : checkEnergy p d k = true)
    {f : ℝ → ℝ} (e : ∀ t, (d:ℝ)*f t = eval p t) :
    (∫ t in (0:ℝ)..1, (f t)^2) ≤ (k:ℝ) := by
  unfold checkEnergy at h
  obtain ⟨u,v⟩ := of_decide_eq_true h
  have P : 0 < (d:ℝ) := by exact_mod_cast u
  have B := total_den (prod p p) 0
  have A : ((total (prod p p) 0).num:ℝ) ≤ k * ((d:ℝ)^2 * (total (prod p p) 0).den) := by
    exact_mod_cast v
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos P)
  rw [← intervalIntegral.integral_const_mul]
  have F (t : ℝ) : (d:ℝ)^2*(f t)^2 = eval (prod p p) t*t^0 := by
    rw [← mul_pow,e,prod_eval,pow_zero,mul_one,sq]
  simp_rw [F]
  rw [total_value,div_le_iff₀ B]
  linarith only [A]

theorem q_norm : (∫ t in (0:ℝ)..1, (Q 0 t)^2) ≤ 0.38 := by
  have H := energy_of (p:=terms 0) (d:=1000) (k:=38) (by decide +kernel)
    (f:=fun t ↦ Q 0 t*10) (by intro t; unfold Q; push_cast; ring)
  simp_rw [mul_pow] at H
  rw [intervalIntegral.integral_mul_const] at H
  norm_num at H
  linarith

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.Q_D
#check @Ruler170.FinitePoly.Tiny.profile_eq
#check @Ruler170.FinitePoly.Tiny.energy_of
#check @Ruler170.FinitePoly.Tiny.q_norm
#print axioms Ruler170.FinitePoly.Tiny.Q_D
#print axioms Ruler170.FinitePoly.Tiny.profile_eq
#print axioms Ruler170.FinitePoly.Tiny.energy_of
#print axioms Ruler170.FinitePoly.Tiny.q_norm
