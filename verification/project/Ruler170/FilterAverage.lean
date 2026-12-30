module

public import Ruler170.FilterWitness

/-! Evaluación de tests continuos sobre la ley del filtro y simetrización interior. -/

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




def average (f g : ℝ → ℝ) (x : ℝ) := ∫ y, f y*g (x-y)
def test (f g : ℝ → ℝ) := ∫ x, f x * average f g x

namespace Shape
variable {f g : ℝ → ℝ} (s : Shape f)

include s

theorem mult_int (c : Continuous g) : Integrable (fun x ↦ f x * g x) := by
  have E := Borel.product s.regular.first
    ⟨_,(Shares.restricted (a:=-0.055) (b:=0.055) c).good⟩
  refine E.congr (ae_of_all _ fun x ↦ ?_)
  by_cases a : x ∈ Icc (-0.055:ℝ) 0.055
  · simp [a]
  simp [s.off x a]

theorem test_read (hg : Good g) :
    s.factor.pairing g = test f g := by
  change Shares.cross s.factor s.factor (⟨g,hg⟩ : Test).val = _
  rw [cross_read,← read_right]
  change read (Borel.right (signed f s.regular.first) ⟨g,hg⟩) (signed f s.regular.first) = _
  rw [signed_read]
  exact integral_congr_ae (ae_of_all _ fun x ↦ congrArg (fun z ↦ f x * z)
    (AtZero.low_eval (f:=⟨f,s.regular.good⟩) s.regular.first ⟨g,hg⟩ x))

theorem test_cut (g : ℝ → ℝ) :
    test f ((Icc (-0.11) 0.11).indicator g) = test f g := by
  unfold test
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Icc (-0.055:ℝ) 0.055
  · congr 1
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ Icc (-0.055:ℝ) 0.055
    · have h : x-y ∈ Icc (-0.11:ℝ) 0.11 :=
        ⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩
      simp only [indicator_of_mem h]
    simp only [s.off y hy,zero_mul]
  simp only [s.off x hx,zero_mul]

theorem average_even (c : Continuous g) (x : ℝ) :
    2*average f g x = ∫ y, f y*(g (x-y)+g (x+y)) := by
  have A := s.mult_int (g:=fun y ↦ g (x-y)) (by fun_prop)
  have B := s.mult_int (g:=fun y ↦ g (x+y)) (by fun_prop)
  have E := integral_neg_eq_self (fun y ↦ f y*g (x+y))
  simp only [s.even,← sub_eq_add_neg] at E
  simp only [mul_add,integral_add A B,E,average,two_mul]

end Shape

namespace Valid
variable {n : Pair} (s : Valid n)

theorem action {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x, g x ∂s.filter.K) = ∑ i, test (n i) g := by
  have I : (∫ x, g x ∂s.filter.K) =
      ∫ x, (Icc (-0.11) 0.11).indicator g x ∂s.filter.K := by
    apply integral_congr_ae
    filter_upwards [s.filter.band] with x hx
    exact (indicator_of_mem hx g).symm
  rw [I,s.plain (Shares.restricted hg).good]
  exact Finset.sum_congr rfl fun i _ ↦
    ((s.shape i).test_read (Shares.restricted hg).good).trans ((s.shape i).test_cut _)

end Valid

end Filtration

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Filtration.Shape.average_even
#check @Filtration.Valid.action
#print axioms Filtration.Shape.average_even
#print axioms Filtration.Valid.action
