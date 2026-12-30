module
public import Ruler170.FocusQuestion

/- Private test of the definitional content and an unconditional consequence.
   No import of this file occurs in the development. -/
@[expose] public section
open Real MeasureTheory Set
open Ruler170 Ruler170.Exact Ruler170.Reduction Ruler170.Stationary
noncomputable section
namespace EqualityAudit

example : phi = fun (f : ℝ → ℝ) (t : ℝ) ↦ ∫ y, f y * f (y+t) := rfl
example : Contact.Shape = fun f : ℝ → ℝ ↦ Measurable f ∧ 0 < f 1 ∧
    ∀ t, f t = (Icc (0:ℝ) 1).indicator
      (fun x ↦ f 1 * max 0 (1 - ∫ y, f y * f (y+x))) t := rfl
example : Contact.cost = fun f : ℝ → ℝ ↦ (f 1)⁻¹ + ∫ x in Icc (0:ℝ) 1, f x := rfl
example : Contact.costs = Contact.cost '' {f | Contact.Shape f} := rfl
example : Solution = fun (a b : ℝ) (h w : ℝ → ℝ) ↦
    Candidate a b h ∧ Adjoint a b h w ∧ 1 - (∫ t, w t * h t) = 0 := rfl
example : Profile.measure = fun (a : ℝ) (h : ℝ → ℝ) ↦
    a.toNNReal • Measure.dirac (0:ℝ) +
    volume.withDensity (fun x ↦ ENNReal.ofReal (h x)) := rfl
example : reflect = fun μ : Measure ℝ ↦ μ.map (fun x ↦ 1-x) := rfl

def extremals : Set (Measure ℝ) :=
  {μ : Measure ℝ | IsFiniteMeasure μ ∧ SparseRulers.Feasible μ ∧
    μ.real (Icc 0 1) = Question.erdos170.answer}

theorem two_minimizers :
    ∃ a b h w, Solution a b h w ∧
      Question.erdos170.answer = a + (∫ t in Icc b 1, h t) ∧
      Profile.measure a h ≠ reflect (Profile.measure a h) ∧
      extremals = {Profile.measure a h, reflect (Profile.measure a h)} := by
  obtain ⟨a,b,h,w,S,_⟩ := Short.selected
  exact ⟨a,b,h,w,S,Short.integral_value S,
    Erdos170.erdos170.distinct_profiles S,Erdos170.erdos170.minimizers S⟩

theorem cardinal : extremals.ncard = 2 := by
  obtain ⟨a,_,h,_,_,_,ne,e⟩ := two_minimizers
  rw [e]
  exact Set.ncard_pair ne

end EqualityAudit
#check @EqualityAudit.two_minimizers
#check @EqualityAudit.cardinal
#print axioms EqualityAudit.two_minimizers
#print axioms EqualityAudit.cardinal
