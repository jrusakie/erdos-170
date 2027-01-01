module

public import Ruler170.TinyBand

/-! Frecuencia angular en las dos extensiones por paridad. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter
open scoped Topology
open Strip
namespace Tiny

def image (j : ℕ) (g : ℝ → ℝ) (x : ℝ) :=
  (∫ t in (0:ℝ)..1, g t * trig j (x*t)) / π

theorem image_zero (g : ℝ → ℝ) : image 0 g = cosine g := by
  funext x
  simp [image,cosine,trig]

theorem band_pair {j : ℕ} (a : j ≤ 1) (x t v : ℝ) :
    phase x t * (v:ℂ) + phase x (-t) * (((-1:ℝ)^j*v:ℝ):ℂ) =
    Strip.unit j * ((2*(v*trig j (x*t)):ℝ):ℂ) := by
  rw [phase_split,phase_split,mul_neg,cos_neg,sin_neg]
  interval_cases j
  · simp only [Strip.unit,trig,ite_true,pow_zero,one_mul]
    push_cast
    ring
  simp only [Strip.unit,trig,show (1:ℕ) ≠ 0 by decide,ite_false,pow_one]
  push_cast
  ring

theorem band_wave {g : ℝ → ℝ} (h : Continuous g) {j : ℕ} (a : j ≤ 1) (x : ℝ) :
    wave (band j g) x = Strip.unit j * ((2*π*image j g x:ℝ):ℂ) := by
  let f := fun t ↦ phase x t * (g t:ℂ)
  let k := fun t ↦ phase x (-t) * (((-1:ℝ)^j*g t:ℝ):ℂ)
  have C : Continuous f := by unfold f phase;fun_prop
  have K : Continuous k := by unfold k phase;fun_prop
  have I : IntegrableOn f (Icc 0 1) := C.integrableOn_Icc
  have J : IntegrableOn k (Ioc 0 1) := K.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have H (t : ℝ) : phase x t * (band j g t:ℂ) =
      (Icc (0:ℝ) 1).indicator f t + (Ioc (0:ℝ) 1).indicator k (-t) := by
    by_cases b : t ∈ Icc (0:ℝ) 1 <;> by_cases c : -t ∈ Ioc (0:ℝ) 1 <;>
      simp [band,f,k,b,c,mul_add]
  rw [Affine.Spill.Filtration.wave]
  simp only [H]
  rw [integral_add (I.integrable_indicator measurableSet_Icc) (J.integrable_indicator measurableSet_Ioc).comp_neg,
    integral_neg_eq_self ((Ioc (0:ℝ) 1).indicator k) volume,integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Ioc,integral_Icc_eq_integral_Ioc,← integral_add (I.mono_set Ioc_subset_Icc_self) J]
  simp only [f,k,band_pair a,integral_const_mul,integral_complex_ofReal,image,
    intervalIntegral.integral_of_le zero_le_one]
  have P := pi_pos
  congr 2
  field_simp

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.band_pair
#check @Ruler170.FinitePoly.Tiny.band_wave
#print axioms Ruler170.FinitePoly.Tiny.band_pair
#print axioms Ruler170.FinitePoly.Tiny.band_wave
