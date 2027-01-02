module

public import Ruler170.ReserveFilterResult

/-! Perfiles pares de signo libre y sus dos medidas positivas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Filtration
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact



structure Shape (f : ℝ → ℝ) : Prop where
  regular : Signal f
  even : ∀ t, f (-t) = f t
  off : ∀ t, t ∉ Icc (-0.055) 0.055 → f t = 0

def tilted (a : ℝ) (f : ℝ → ℝ) := fun x ↦ exp (a*x)*f x

theorem tilted_zero (f : ℝ → ℝ) : tilted 0 f = f := by
  ext x
  simp [tilted]

def densityFactor {f : ℝ → ℝ} (h : Signal f) : Factor :=
  ⟨Borel.plus f,Borel.plus (-f),Borel.finite h.first,Borel.finite h.first.neg⟩

theorem reflect_plus {f : ℝ → ℝ} (hf : Measurable f) (e : ∀ t, f (-t) = f t) :
    (Borel.plus f).map Neg.neg = Borel.plus f := by
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  have hn : Measurable (fun x ↦ g (-x)) := hg.comp measurable_neg
  rw [Borel.plus,lintegral_map hg measurable_neg,
    lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal hn,
    lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal hg]
  rw [← lintegral_neg_eq_self ((fun x ↦ ENNReal.ofReal (f x)) * g)]
  simp only [Pi.mul_apply,e]

theorem tuned_plus (a : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    tuned a (Borel.plus f) = Borel.plus (tilted a f) := by
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  have he : Measurable (fun x : ℝ ↦ exp (a*x)) := by fun_prop
  rw [tuned,Borel.plus,Borel.plus,lintegral_withDensity_eq_lintegral_mul _
      he.ennreal_ofReal hg,lintegral_withDensity_eq_lintegral_mul _
      hf.ennreal_ofReal (he.ennreal_ofReal.mul hg),
      lintegral_withDensity_eq_lintegral_mul _ ((show Measurable (tilted a f) from he.mul hf).ennreal_ofReal) hg]
  apply lintegral_congr
  intro t
  simp only [Pi.mul_apply,tilted,ENNReal.ofReal_mul (exp_pos _).le]
  ac_rfl

namespace Shape
variable {f : ℝ → ℝ} (s : Shape f)

def factor := densityFactor s.regular

theorem fits : enclosed 0.055 s.factor :=
  ⟨plus_ae s.regular.good.meas s.off,plus_ae s.regular.good.meas.neg
    fun t h ↦ by simp [s.off t h]⟩

theorem mirror : s.factor.pos.map Neg.neg = s.factor.pos ∧
    s.factor.neg.map Neg.neg = s.factor.neg :=
  ⟨reflect_plus s.regular.good.meas s.even,
    reflect_plus s.regular.good.meas.neg fun t ↦ by simp [s.even]⟩

include s in
theorem tilt (a : ℝ) : Signal (tilted a f) := by
  have E : Continuous fun x : ℝ ↦ exp (a*x) := by fun_prop
  have q := Shares.times (Shares.restricted (a:=-0.055) (b:=0.055) E) s.regular.good
  convert q using 1
  funext t
  by_cases h : t ∈ Icc (-0.055:ℝ) 0.055
  · rw [indicator_of_mem h]; rfl
  simp [tilted,s.off t h]

theorem phase (a : ℝ) : phased a s.factor s.fits = densityFactor (s.tilt a) := by
  have ext (m n : Factor) (a : m.pos = n.pos) (b : m.neg = n.neg) : m = n := by
    cases m; cases n; congr
  apply ext
  · exact tuned_plus a s.regular.good.meas
  change tuned a (Borel.plus (-f)) = Borel.plus (-tilted a f)
  rw [tuned_plus a s.regular.good.meas.neg]
  congr 1
  funext t
  simp [tilted]

end Shape

end Filtration

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Filtration.Shape.fits
#check @Filtration.Shape.mirror
#check @Filtration.Shape.phase
#print axioms Filtration.Shape.fits
#print axioms Filtration.Shape.mirror
#print axioms Filtration.Shape.phase
