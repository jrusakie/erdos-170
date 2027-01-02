module

public import Ruler170.ShareSum
public import Ruler170.PointwiseBound

/-!
# Coupling estimates with the actual two projections

The product terms in the two scalar inequalities use the very
same two signals as in the projected estimate for the cluster.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

open Ruler170.Reduction

theorem monotone {x m n C : ℝ} (h : Translation.Enclosure C x m) (l : m ≤ n) :
    Translation.Enclosure C x n := by
  obtain ⟨a,b,t⟩ := h
  refine ⟨a,b,?_⟩
  split_ifs at t ⊢
  · rcases t with ⟨r,s⟩|⟨r,s⟩
    · exact Or.inl ⟨r,s.trans l⟩
    exact Or.inr ⟨r,s.trans l⟩
  all_goals exact t.trans l

structure Family where
  bound : ℝ → ℝ
  contour : ℝ → Signals

variable {s : Setting} (u : Smoothed s) (A : Axes) (F : Signals)

structure Family.InGap (p : Family) (C : ℝ) : Prop where
  envelope : ∀ t ∈ Ioo (0:ℝ) s.b, Translation.Enclosure C t (p.bound t)
  regular : ∀ t ∈ Ioo (0:ℝ) s.b, Valid (p.contour t)
  price : ∀ t ∈ Ioo (0:ℝ) s.b, gap.price A (p.contour t) ≤ Translation.price t
  expansion : ∀ t ∈ Ioo (0:ℝ) s.b, p.bound t + pairing F (p.contour t) ≤
    u.gapTest.val t + power F

structure Family.InExcess (p : Family) : Prop where
  positive : ∀ t ∈ Icc s.b 1, 0.058 ≤ p.bound t
  regular : ∀ t ∈ Icc s.b 1, Valid (p.contour t)
  price : ∀ t ∈ Icc s.b 1, excess.price A (p.contour t) ≤ Smoothed.fixedPrice
  expansion : ∀ t ∈ Icc s.b 1, p.bound t + pairing F (p.contour t) ≤
    u.excessTest.val t + Smoothed.fee t*power F

theorem from_gap {p : Family} {C : ℝ} (r : Valid F) (h : p.InGap u A F C) :
    u.GapTest (power F) C (gap.joint A F) := by
  intro t ht
  apply monotone (h.envelope t ht)
  have e : 0 < Translation.price t := by
    have := ht.1
    unfold Translation.price
    positivity
  have E := gap.lower A r (h.regular t ht) e (h.price t ht)
  unfold Smoothed.allow
  linarith only [h.expansion t ht,E]

theorem from_excess {p : Family} (r : Valid F) (h : p.InExcess u A F) :
    u.ExcessTest (power F) (excess.joint A F) := by
  intro t ht
  have e : 0 < Smoothed.fixedPrice := by unfold Smoothed.fixedPrice; positivity
  have E := excess.lower A r (h.regular t ht) e (h.price t ht)
  unfold Smoothed.allow
  linarith only [h.positive t ht,h.expansion t ht,E]

end Ruler170.Shares

namespace Ruler170.Borel.Setting
open Ruler170.Spectral Ruler170.Shares

variable (s : Setting) (d : Localization.Data s.a s.b s.μ)
    {k : Tilt} {M : Factors} (w : Corners s)

theorem valid (M : Factors) : Valid (s.components M) :=
  fun i ↦ s.signal.apply (M i)

include d w in
theorem power_eq (h : Matches M k.H) :
    Shares.power (s.components M) = s.energy k := by
  have C := canonical (s.regular M) (fun i ↦ (s.valid M i).good)
  have R : (s.tests d k w).Wave (distribution (s.components M)) :=
    s.lag_wave h (s.tests d k w) rfl
  have : IsFiniteMeasure (distribution (s.components M)) := finite_distribution (s.regular M)
  exact C.sum.trans R.mass

end Ruler170.Borel.Setting
#print axioms Ruler170.Shares.from_gap
#print axioms Ruler170.Borel.Setting.power_eq
