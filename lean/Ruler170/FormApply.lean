module

public import Ruler170.FormRecipe

/-!
# Applying the same comparison to both components

The upper comparison is applied to the absolute value of each
component. In the lower comparison the signs must be retained.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares

variable {k : Tilt} (p : Profiles k) (s : Setting) (w : Corners s) (A : Axes)
    (d : Localization.Data s.a s.b s.μ) {P : Grid}

theorem absolute_signal {F : ℝ → ℝ} (a : Signal F) : Signal fun x ↦ |F x| := by
  obtain ⟨C,c⟩ := a.good.bdd
  exact ⟨⟨a.good.meas.abs,C,fun x ↦ by rw [abs_abs]; exact c x⟩,a.first.abs⟩

theorem upper (c : (recipe s w A).Comparison P) (i : Fin 2) :
    (∫ z, tested (s.components p.T i) z ∂Split.base s.b) ≤
      P.upper (fun x ↦ |s.components p.T i x|) := by
  refine (c _ (absolute_signal (s.valid p.T i)) ?_).1
  intro x hx
  simp only [supported p s w A i x hx,abs_zero]

theorem lower (h : p.Even) (c : (recipe s w A).Comparison P)
    (a : ℝ) (ha : a ∈ ({0.6219,0.6303} : Set ℝ)) (r : ℝ) (hr : r ∈ ({-0.0048,0.0071} : Set ℝ)) :
    (∑ i, P.lower a r (s.components p.T i)) ≤
      (s.tests d k w).trialForm (distribution (s.components p.T)) a r -
      (s.tests d k w).needed (p.horizontal A s) (p.vertical A s) := by
  rw [form_sum p s w A d h]
  exact Finset.sum_le_sum fun i _ ↦
    (c _ (s.valid _ i) (supported p s w A i)).2 a ha r hr

def cluster (q : Point) :=
  (q.s.tests q.d q.k q.w).Direct (q.s.energy q.k)

def BySignal (q : Point) := q.p.Even ∧ ResidualTests q.s.b q.s.h q.s.p ∧
  cluster q ∧ (recipe q.s q.w q.axes).Comparison q.grid

theorem by_signal (c : Cover BySignal) : Cover Rows := by
  apply c.weaken
  rintro q ⟨h,r,b,e⟩
  exact ⟨r,b,upper q.p q.s q.w q.axes e,lower q.p q.s q.w q.axes q.d h e⟩

end Ruler170.Forms
#print axioms Ruler170.Forms.by_signal
