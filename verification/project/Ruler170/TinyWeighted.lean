module

public import Ruler170.TinyCorrelation

/-! Energías ponderadas del perfil espacial antes del corte. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Ruler170.Affine.Spill
open Filter
open scoped Topology
open Strip
namespace Tiny

def lowWeight (x : ℝ) := (225/16+x^2)*f x
def highWeight (x : ℝ) := (40+x^2)*(x*f x)

theorem image_bend {g u : ℝ → ℝ} (h : Continuous g) (k : Continuous u)
    (j : ℕ) (c x : ℝ) :
    image j (fun s ↦ c*g s-u s) x = c*image j g x-image j u x := by
  have E : Continuous (fun t ↦ trig j (x*t)) := by unfold trig;split <;> fun_prop
  simp only [image,sub_mul,mul_assoc]
  rw [intervalIntegral.integral_sub (f:=fun t ↦ c*(g t*trig j (x*t))) (g:=fun t ↦ u t * trig j (x*t))
    ((continuous_const.mul (h.mul E)).intervalIntegrable _ _)
    ((k.mul E).intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  ring

theorem low_image : image 0 (fun s ↦ 225/16 * Q 0 s - Q 2 s) = lowWeight := by
  funext x
  rw [image_bend (Q_cont 0) (Q_cont 2),image_two,lowWeight,f]
  ring

theorem high_image : image 1 (fun s ↦ 40 * Q 1 s - Q 3 s) = -highWeight := by
  funext x
  rw [image_bend (Q_cont 1) (Q_cont 3),image_one,image_three,Pi.neg_apply,highWeight]
  ring

def Energy (p : ℝ → ℝ) (c : ℝ) :=
  Integrable (fun x ↦ (p x)^2) ∧ π*(∫ x, (p x)^2) ≤ c

theorem energy_image {g : ℝ → ℝ} (h : Continuous g) {j : ℕ} (a : j ≤ 1) {c : ℝ}
    (b : (∫ t in (0:ℝ)..1, g t^2) ≤ c) : Energy (image j g) c :=
  ⟨image_int h a,(image_energy h a).trans_le b⟩

theorem low_energy : Energy lowWeight 124 := by
  rw [← low_image]
  exact energy_image ((continuous_const.mul (Q_cont 0)).sub (Q_cont 2)) (by decide) energy

theorem high_energy : Energy highWeight 5076 := by
  have H := energy_image (g:=fun t ↦ 40 * Q 1 t - Q 3 t)
    ((continuous_const.mul (Q_cont 1)).sub (Q_cont 3)) (by decide : (1:ℕ) ≤ 1) energy3
  simpa only [high_image,Energy,Pi.neg_apply,neg_sq] using H

theorem six_energy : Energy (fun x ↦ x^3*f x) 1961 := by
  rw [← image_three]
  exact energy_image (Q_cont _) (by decide) third_norm

theorem f_energy : Energy f 0.38 :=
  energy_image (Q_cont 0) (by decide : (0:ℕ) ≤ 1) q_norm

theorem Energy.bill {g : ℝ → ℝ} {a c : ℝ} (h : Energy g a) (l : 0 ≤ c)
    (k : a ≤ 3.14*c) : (∫ x, g x^2) ≤ c := by
  apply le_of_mul_le_mul_left _ pi_pos
  exact h.2.trans (k.trans (mul_le_mul_of_nonneg_right Real.pi_gt_d2.le l))

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.low_energy
#check @Ruler170.FinitePoly.Tiny.high_energy
#check @Ruler170.FinitePoly.Tiny.six_energy
#check @Ruler170.FinitePoly.Tiny.f_energy
#check @Ruler170.FinitePoly.Tiny.Energy.bill
#print axioms Ruler170.FinitePoly.Tiny.low_energy
#print axioms Ruler170.FinitePoly.Tiny.high_energy
#print axioms Ruler170.FinitePoly.Tiny.six_energy
#print axioms Ruler170.FinitePoly.Tiny.f_energy
#print axioms Ruler170.FinitePoly.Tiny.Energy.bill
