module

public import Ruler170.TinyIntegrable

/-! Masa, segundo momento y cancelación de los dos primeros órdenes de la transformada. -/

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

theorem wave_f (t : ℝ) :
    Filtration.wave f t = (band 0 (Q 0) (-t):ℂ) := by
  have B := invert (Q_cont 0) (j:=0) (by decide) f_int rfl
    (t:=t) (band_cont (Q_cont 0) (Q_end (by decide))).continuousAt
  simpa only [Strip.unit,ite_true,one_mul] using B

theorem wave_zero (g : ℝ → ℝ) : Filtration.wave g 0 = Complex.ofReal (∫ t, g t) := by
  simp [Filtration.wave,phase,integral_complex_ofReal]

theorem f_mass : (∫ x, f x) = 1 := by
  have E := wave_f 0
  rw [wave_zero,neg_zero,band_even,indicator_of_mem
    (show (0:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num),abs_zero,Q_head.1] at E
  exact Complex.ofReal_injective E

theorem f_two : (∫ x, x^2*f x) = 5.775 := by
  have B := invert (Q_cont 2) (j:=0) (by decide) xxf_int.neg image_two
    (t:=0) (band_cont (Q_cont 2) (Q_end (by decide))).continuousAt
  simp only [Strip.unit,ite_true,one_mul,wave_zero,neg_zero,band_even,Pi.neg_apply,
    integral_neg,indicator_of_mem (show (0:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num),abs_zero] at B
  have E := Complex.ofReal_injective B
  linarith only [E,Q_head.2.2]

theorem cancel_f {t : ℝ} (h : 1 < t) : Filtration.wave f t = 0 := by
  rw [wave_f,band_off _ _ (by rw [abs_neg,abs_of_pos (by linarith : 0 < t)];exact h),
    Complex.ofReal_zero]

theorem cancel_xf {t : ℝ} (h : 1 < t) : Filtration.wave (fun x ↦ x*f x) t = 0 := by
  have W : image 1 (Q 1) = -(fun x ↦ x*f x) := by rw [image_one];ext;simp
  have B := invert (Q_cont 1) (j:=1) (by decide) xf_int.neg W (t:=t) (band_away 1 _ h)
  rw [band_off _ _ (by rw [abs_neg,abs_of_pos (by linarith : 0 < t)];exact h),
    Complex.ofReal_zero] at B
  have P := (mul_eq_zero.mp B).resolve_left (by simp [Strip.unit])
  simp only [Filtration.wave,Pi.neg_apply,Complex.ofReal_neg,mul_neg,integral_neg,neg_eq_zero] at P
  exact P

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.wave_f
#check @Ruler170.FinitePoly.Tiny.f_mass
#check @Ruler170.FinitePoly.Tiny.f_two
#check @Ruler170.FinitePoly.Tiny.cancel_f
#check @Ruler170.FinitePoly.Tiny.cancel_xf
#print axioms Ruler170.FinitePoly.Tiny.wave_f
#print axioms Ruler170.FinitePoly.Tiny.f_mass
#print axioms Ruler170.FinitePoly.Tiny.f_two
#print axioms Ruler170.FinitePoly.Tiny.cancel_f
#print axioms Ruler170.FinitePoly.Tiny.cancel_xf
