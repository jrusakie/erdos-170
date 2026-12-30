module

public import Ruler170.SingleWave

/-!
# Attaching the five Gram tests to the continuous estimates

Projection errors are inputs. The signs of the five forms, the bounds
with the high components present and the vertex inequalities are outputs.
-/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Borel.Smoothed
open Ruler170.Spectral

variable {s : Setting} (u : Smoothed s)

def totalPower := |read u.L s.R|

def needed (x y : ℝ) := 0.041*u.totalPower+x+0.25*y
def trialForm (σ : Measure ℝ) (a r : ℝ) :=
  expression u.fixedForm u.slopeForm (level σ) (pair s.b σ-radius*u.totalPower) a r

structure Approx (G : Grid) (x y : ℝ) (σ : Measure ℝ) (F : Signals) : Prop where
  waves : u.Wave σ
  samples : Samples σ F
  tail : s.A*loss s.V σ ≤ leakage s.V
  upper : ∀ i, (∫ z, tested (F i) z ∂Split.base s.b) ≤ G.upper (fun x ↦ |F i x|)
  lower : ∀ a ∈ ({0.6219,0.6303} : Set ℝ), ∀ r ∈ ({-0.0048,0.0071} : Set ℝ),
    (∑ i, G.lower a r (F i)) ≤ u.trialForm σ a r - u.needed x y

def Projected (G : Grid) (x y : ℝ) : Prop :=
  (∃ (σ : Measure ℝ) (F : Signals), IsFiniteMeasure σ ∧ u.Approx G x y σ F) ∧
  u.Direct u.totalPower

variable {u} {G : Grid} {x y : ℝ} {σ : Measure ℝ} [IsFiniteMeasure σ] {F : Signals}

theorem Approx.margin (v : G.Valid) (p : u.Approx G x y σ F)
    (a : ℝ) (ha : a ∈ ({0.6219,0.6303} : Set ℝ)) (r : ℝ)
    (hr : r ∈ ({-0.0048,0.0071} : Set ℝ)) :
    u.needed x y + 0.00593*u.totalPower ≤ u.trialForm σ a r := by
  rw [add_comm,← le_sub_iff_add_le]
  refine le_trans ?_ (p.lower a ha r hr)
  have e : ∑ i, Spectral.weight (F i) = u.totalPower := p.samples.sum.trans p.waves.mass
  rw [← e,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ v.form_bound (p.samples.regular i) _ ha _ hr

theorem Approx.frequency (v : G.Valid) (p : u.Approx G x y σ F) :
    u.Frequencies u.totalPower x y σ := by
  refine ⟨p.waves.mass,p.waves.front,p.waves.density,?_,p.tail,?_⟩
  · have h : σ.real univ = u.totalPower := p.waves.mass
    rw [← h]
    exact p.samples.price v p.upper
  intro a ha r hr
  have n : 0 ≤ u.totalPower := abs_nonneg _
  exact (le_add_of_nonneg_right (by positivity)).trans (p.margin v a ha r hr)

theorem Projected.costs (v : G.Valid) (p : u.Projected G x y) : u.Costs u.totalPower x y := by
  obtain ⟨⟨σ,F,i,h⟩,d⟩ := p
  exact ⟨⟨σ,i,h.frequency v⟩,d⟩

end Ruler170.Borel.Smoothed
#print axioms Ruler170.Borel.Smoothed.Approx.margin
#print axioms Ruler170.Borel.Smoothed.Projected.costs
