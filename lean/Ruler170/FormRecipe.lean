module

public import Ruler170.FormSpectrum

/-!
# A single-signal comparison on a fixed interval

The input contains only the reference functions, the interval,
the two directions and the five matrices. No competitor, cluster
law, mixture profile or spectral measure occurs in this test.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares

structure Recipe where
  b : ℝ
  m : ℝ
  h : ℝ → ℝ
  p : ℝ → ℝ
  W : ℝ → ℝ
  Y : ℝ → ℝ
  axes : Axes

namespace Recipe
variable (c : Recipe)

def low (F : ℝ → ℝ) :=
  -differenceForm c.b c.W F/2 + differenceForm c.b (fun _ ↦ 1) F/(2*c.m) +
    lineForm c.b c.h F

def high (F : ℝ → ℝ) :=
  lineForm c.b c.p F + differenceForm c.b c.Y F

def reserved (F : ℝ → ℝ) :=
  0.041 * Spectral.weight F + dot c.axes.u F ^ 2 + 0.25 * dot c.axes.v F ^ 2

def value (a r : ℝ) (F : ℝ → ℝ) : ℝ :=
  expression (c.low F) (c.high F) (frequency F)
    (paired c.b F-radius*Spectral.weight F) a r - c.reserved F

def supported (F : ℝ → ℝ) : Prop :=
  ∀ x ∉ Icc (c.b-0.055) 1.055, F x = 0

def Comparison (P : Grid) : Prop :=
  ∀ F, Signal F → c.supported F →
    paired c.b F ≤ P.upper F ∧
    ∀ a ∈ ({0.6219,0.6303} : Set ℝ), ∀ r ∈ ({-0.0048,0.0071} : Set ℝ),
      P.lower a r F ≤ c.value a r F

end Recipe

def recipe (s : Setting) (w : Corners s) (A : Axes) : Recipe :=
  ⟨s.b,s.m,s.h,s.p,w.W.val,w.Y.val,A⟩

variable {k : Tilt} (p : Profiles k) (s : Setting)
    (w : Corners s) (A : Axes) (d : Localization.Data s.a s.b s.μ)

theorem supported (i : Fin 2) : (recipe s w A).supported (s.components p.T i) := by
  intro x hx
  apply p.confined_to
  intro a
  exact hx (show x ∈ Icc (s.b-0.055) (1.055:ℝ) from
    ⟨by linarith only [a.1,p.cap],by linarith only [a.2,p.cap]⟩)

theorem reserved_sum :
    (s.tests d k w).needed (p.horizontal A s) (p.vertical A s) =
      ∑ i, (recipe s w A).reserved (s.components p.T i) := by
  have E : (s.tests d k w).totalPower = Shares.power (s.components p.T) :=
    (s.power_eq d w p.match_H).symm
  rw [Smoothed.needed,E]
  simp only [Recipe.reserved,Shares.power,Profiles.horizontal,Profiles.vertical,
    projected,Finset.sum_add_distrib,← Finset.mul_sum]
  rfl

theorem form_sum (e : p.Even) (a r : ℝ) :
    (s.tests d k w).trialForm (distribution (s.components p.T)) a r -
      (s.tests d k w).needed (p.horizontal A s) (p.vertical A s) =
      ∑ i, (recipe s w A).value a r (s.components p.T i) := by
  have E : (s.tests d k w).totalPower = Shares.power (s.components p.T) :=
    (s.power_eq d w p.match_H).symm
  rw [reserved_sum,Smoothed.trialForm,E,fixed_sum p s w d e,slope_sum p s w d e,
    level_sum (s.valid _),pair_sum (s.valid _)]
  simp only [Recipe.value,expression,Shares.power,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div]
  rfl

end Ruler170.Forms
#print axioms Ruler170.Forms.form_sum
