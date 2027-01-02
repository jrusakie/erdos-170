module

public import Ruler170.FilterMoments

/-! La suma de las partes del factor es la medida con densidad igual al módulo. -/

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




def absolute (f : ℝ → ℝ) (x : ℝ) := |f x|
def size (f : ℝ → ℝ) := ∫ x, |f x|
def firstAbs (f : ℝ → ℝ) := ∫ x, |f x| * |x|
def secondAbs (f : ℝ → ℝ) := ∫ x, |f x| * x^2

namespace Shape
variable {f g : ℝ → ℝ} (s : Shape f)

include s in
theorem abs : Shape (absolute f) := by
  obtain ⟨c,h⟩ := s.regular.good.bdd
  exact ⟨⟨⟨s.regular.good.meas.abs,c,fun x ↦ (abs_abs _).trans_le (h x)⟩,
    s.regular.first.abs⟩,fun x ↦ by simp [absolute,s.even],
    fun t j ↦ by simp [absolute,s.off t j]⟩

theorem variation : s.factor.pos + s.factor.neg = Borel.plus (absolute f) := by
  change Borel.plus f + Borel.plus (-f) = _
  rw [Borel.plus,Borel.plus,← withDensity_add_left s.regular.good.meas.ennreal_ofReal,
    Borel.plus]
  congr 1
  funext t
  simp only [Pi.add_apply,Pi.neg_apply,absolute]
  rcases le_total (f t) 0 with h|h
  · rw [ENNReal.ofReal_of_nonpos h,zero_add,abs_of_nonpos h]
  rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h),add_zero,abs_of_nonneg h]

theorem charge (hg : Continuous g) :
    (∫ x, g x ∂s.factor.pos) + (∫ x, g x ∂s.factor.neg) =
      ∫ x, |f x| * g x := by
  have int {μ : Measure ℝ} [IsFiniteMeasure μ] (a : Shares.confined 0.055 μ) :
      Integrable g μ := by
    have H : IntegrableOn g (Icc (-0.055:ℝ) 0.055) μ := hg.integrableOn_Icc
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem a] at H
  rw [← integral_add_measure (int s.fits.1) (int s.fits.2),s.variation,Borel.plus,
    integral_withDensity_eq_integral_toReal_smul₀ s.abs.regular.first.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [absolute,ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul]

include s in
theorem fees (a b c : ℝ) :
    (∫ x, |f x| * (a + b*|x| + c*x^2)) = a*size f + b*firstAbs f + c*secondAbs f := by
  have A : Integrable (fun x ↦ |f x|) volume := s.regular.first.abs
  have B : Integrable (fun x ↦ |f x| * |x|) volume :=
    s.abs.mult_int (g:=fun x ↦ |x|) (by fun_prop)
  have C : Integrable (fun x ↦ |f x| * x^2) volume :=
    s.abs.mult_int (g:=fun x ↦ x^2) (by fun_prop)
  have D : Integrable (fun x ↦ a*|f x| + b*(|f x| * |x|)) volume :=
    (A.const_mul a).add (B.const_mul b)
  simp_rw [show ∀ x, |f x| * (a+b*|x|+c*x^2) = a*|f x| + b*(|f x| * |x|) + c*(|f x| * x^2)
    from fun x ↦ by ring]
  rw [integral_add D (C.const_mul c),integral_add (A.const_mul a) (B.const_mul b),
    integral_const_mul,integral_const_mul,integral_const_mul]
  rfl

end Shape

end Filtration

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Filtration.Shape.variation
#check @Filtration.Shape.charge
#check @Filtration.Shape.fees
#print axioms Filtration.Shape.variation
#print axioms Filtration.Shape.charge
#print axioms Filtration.Shape.fees
