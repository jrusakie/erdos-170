module

public import Ruler170.FilterAverage

/-! Momentos segundo y cuarto del filtro a partir de los momentos firmados de cada perfil. -/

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




def mass (f : ℝ → ℝ) := ∫ x, f x
def two (f : ℝ → ℝ) := ∫ x, f x*x^2
def four (f : ℝ → ℝ) := ∫ x, f x*x^4

def dispersion (n : Pair) := ∑ i, 2*mass (n i)*two (n i)
def fourth (n : Pair) := ∑ i, (2*mass (n i)*four (n i) + 6*two (n i)^2)

namespace Shape
variable {f : ℝ → ℝ} (s : Shape f)

include s

theorem poly (a b c : ℝ) :
    (∫ x, f x*(a + b*x^2 + c*x^4)) = a*mass f + b*two f + c*four f := by
  have B := s.mult_int (g:=fun x ↦ x^2) (by fun_prop)
  have C := s.mult_int (g:=fun x ↦ x^4) (by fun_prop)
  have A := s.regular.first
  simp_rw [show ∀ x, f x*(a+b*x^2+c*x^4) = a*f x + b*(f x*x^2) + c*(f x*x^4) from
    fun x ↦ by ring]
  rw [integral_add (show Integrable (fun x ↦ a*f x + b*(f x*x^2)) volume from (A.const_mul a).add (B.const_mul b)) (C.const_mul c),
    integral_add (A.const_mul a) (B.const_mul b),integral_const_mul,
    integral_const_mul,integral_const_mul]
  rfl

theorem average_two (x : ℝ) :
    average f (fun t ↦ t^2) x = two f + mass f*x^2 + 0*x^4 := by
  have h := s.average_even (g:=fun t ↦ t^2) (by fun_prop) x
  simp_rw [show ∀ y : ℝ, (x-y)^2 + (x+y)^2 = 2*x^2+2*y^2+0*y^4 from
    fun y ↦ by ring] at h
  rw [s.poly] at h
  linarith only [h]

theorem average_four (x : ℝ) :
    average f (fun t ↦ t^4) x = four f + (6*two f)*x^2 + mass f*x^4 := by
  have h := s.average_even (g:=fun t ↦ t^4) (by fun_prop) x
  simp_rw [show ∀ y : ℝ, (x-y)^4 + (x+y)^4 = 2*x^4+(12*x^2)*y^2+2*y^4 from
    fun y ↦ by ring] at h
  rw [s.poly] at h
  linarith only [h]

theorem test_two : test f (fun t ↦ t^2) = 2*mass f*two f := by
  simp only [test,s.average_two,s.poly]
  ring

theorem test_four : test f (fun t ↦ t^4) = 2*mass f*four f + 6*two f^2 := by
  simp only [test,s.average_four,s.poly]
  ring

end Shape

namespace Valid
variable {n : Pair} (s : Valid n)

theorem moment : Gap.moment s.filter = dispersion n := by
  rw [Gap.moment,s.action (by fun_prop)]
  exact Finset.sum_congr rfl fun i _ ↦ (s.shape i).test_two

theorem quartic : Reserve.mFour s.filter.K = fourth n := by
  rw [Reserve.mFour,s.action (by fun_prop)]
  exact Finset.sum_congr rfl fun i _ ↦ (s.shape i).test_four

theorem budget {v : ℝ} (h : dispersion n ≤ (if Reserve.short v then 12.2 else 11.4)*v)
    (w : fourth n ≤ 0.008*v) : Reserve.Budget s.filter v :=
  ⟨s.moment.trans_le h,s.quartic.trans_le w⟩

end Valid

end Filtration

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Filtration.Shape.poly
#check @Filtration.Valid.moment
#check @Filtration.Valid.quartic
#check @Filtration.Valid.budget
#print axioms Filtration.Shape.poly
#print axioms Filtration.Valid.moment
#print axioms Filtration.Valid.quartic
#print axioms Filtration.Valid.budget
