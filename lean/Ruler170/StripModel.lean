module

public import Ruler170.StripTilt

/-! Error de la transformada completa y reducción de la inclinación a sus extremos. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter Finset
open scoped Topology
namespace Strip

theorem clip_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Panel) (g : ℝ → ℝ → E) (h : ∀ t, g t 0 = 0) :
    (∫ t, g t (p.clip t)) = ∫ t in Set.Ioc (-1:ℝ) 1, g t (p.P t) := by
  rw [← integral_Icc_eq_integral_Ioc,← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with t
  by_cases b : t ∈ Set.Icc (-1:ℝ) 1
  · rw [p.clip_eq b,indicator_of_mem b]
  rw [p.clip_zero b,h,indicator_of_notMem b]

theorem wave_model (p : Panel) {a : ℝ} (h : a ∈ Set.Icc (0:ℝ) 0.11) (x : ℝ) :
    ‖wave (tilted a p.clip) x - model p a x‖ ≤ 0.00025*secondAbs p.clip := by
  have C := p.P_cont
  unfold Affine.Spill.Filtration.wave tilted
  rw [clip_int p (fun t y ↦ phase x t * ((exp (a*t)*y:ℝ):ℂ)) (by simp),
    model_eq,secondAbs,clip_int p (fun t y ↦ |y| * t^2) (by simp),
    ← integral_const_mul,← integral_sub]
  · apply norm_integral_le_of_norm_le
    · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [← mul_sub,norm_mul,phase_norm,one_mul,← Complex.ofReal_sub,Complex.norm_real,
      norm_eq_abs,← sub_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_right (exp_cost h (Set.Ioc_subset_Icc_self ht))
      (abs_nonneg _)).trans (by apply le_of_eq; ring)
  · exact (Continuous.integrableOn_Icc (by unfold phase; fun_prop)).mono_set Set.Ioc_subset_Icc_self
  exact (Continuous.integrableOn_Icc (by unfold phase quad; fun_prop)).mono_set Set.Ioc_subset_Icc_self

def synth (a A B C : ℝ) : ℂ := ((A+a^2/2*C:ℝ):ℂ) - ((a*B:ℝ):ℂ)*Complex.I

theorem model_synth {p : Panel} (s : p.Sound) (a x : ℝ) :
    model p a x = synth a (tone p 0 0 x) (tone p 1 1 x) (tone p 0 2 x) := by
  rw [model,osc_tone s (j:=0) (by decide) (by decide),osc_tone s (j:=1) (by decide) (by decide),
    osc_tone s (j:=0) (by decide) (by decide),synth]
  norm_num [unit]
  ring

theorem synth_sq (a A B C : ℝ) :
    ‖synth a A B C‖^2 = (A+a^2/2*C)^2+a^2*B^2 := by
  simp only [synth,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

theorem extremes {a A B C g L : ℝ} (h : a ∈ Set.Icc (0:ℝ) 0.11) (e : 0 ≤ g)
    (l : g*A^2 ≤ L)
    (r : g*((A+0.00605*C)^2+0.0121*B^2) ≤ L) :
    g*‖synth a A B C‖^2 ≤ L := by
  have u : 0 ≤ 0.0121-a^2 := by linarith only [pow_le_pow_left₀ h.1 h.2 2]
  rw [synth_sq]
  linarith only [mul_le_mul_of_nonneg_left l u,mul_le_mul_of_nonneg_left r (sq_nonneg a),
    mul_nonneg (mul_nonneg e u) (mul_nonneg (sq_nonneg a) (sq_nonneg C))]

end Strip

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Strip.wave_model
#check @Ruler170.FinitePoly.Strip.model_synth
#check @Ruler170.FinitePoly.Strip.synth_sq
#check @Ruler170.FinitePoly.Strip.extremes
#print axioms Ruler170.FinitePoly.Strip.wave_model
#print axioms Ruler170.FinitePoly.Strip.model_synth
#print axioms Ruler170.FinitePoly.Strip.synth_sq
#print axioms Ruler170.FinitePoly.Strip.extremes
