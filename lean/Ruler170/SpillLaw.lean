module

public import Ruler170.SpillTriangle

/-! Separación exacta de la ley, común a todos los retardos de la primera ventana. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes

theorem filter_sum (m : Factor) (f g : Test) :
    m.apply (f+g).val = m.apply f.val + m.apply g.val := by
  simp only [Factor.apply,← Switch.spread_eq,Means.add]
  funext t
  change ((mean m.pos f).val t+(mean m.pos g).val t) -
    ((mean m.neg f).val t+(mean m.neg g).val t) =
    ((mean m.pos f).val t-(mean m.neg f).val t) + ((mean m.pos g).val t-(mean m.neg g).val t)
  ring

variable {k : Tilt} (u : Front) (p : Profiles k)

theorem contours_add (b : ℝ) (f g v w : Test) :
    contours p b (f+g) (v+w) = contours p b f v + contours p b g w := by
  funext i t
  simp only [contours,Pi.add_apply,filter_sum]
  ring

def leftBase (t : ℝ) : Test :=
  u.adjusted - shift t u.adjusted - u.adjusted.val u.b • u.rise t

def rightBase (t : ℝ) : Test :=
  shift (-t) u.shape - u.shape + u.shape.val 1 • backTest t

def baseSignals (t : ℝ) : Signals :=
  contours p u.b (leftBase u t) (rightBase u t)

def lawSignals : Signals :=
  contours p u.b (mean u.law u.adjusted - u.adjusted) (u.shape - mean u.law u.shape)

theorem base_valid (t : ℝ) : Shares.Valid (baseSignals u p t) := contour_valid p _ _ _
theorem law_valid : Shares.Valid (lawSignals u p) := contour_valid p _ _ _

theorem split_law (t : ℝ) :
    contours p u.b (u.first t) (u.second t) = baseSignals u p t + lawSignals u p := by
  unfold baseSignals lawSignals
  rw [← contours_add]
  congr 1
  · unfold Front.first leftBase
    abel
  · unfold Front.second rightBase
    abel

def baseRadius (t : ℝ) := min (0.06494+6*t) 0.79994

def BaseBound : Prop := ∀ t ∈ Ioo (0:ℝ) u.b,
  Shares.gap.price chosen (baseSignals u p t) ≤ baseRadius t ^ 2

def LawBound : Prop := Shares.power (lawSignals u p) ≤ (0.08256/5:ℝ)^2

theorem low_of_separate (b : BaseBound u p) (e : LawBound u p) : Low u p := by
  intro t ht
  have P : 0 < baseRadius t := lt_min (by linarith only [ht.1]) (by norm_num)
  rw [split_law]
  refine (gap_increment (base_valid u p t) (law_valid u p) P
    (by norm_num : (0:ℝ) < 0.08256) (b t ht) e).trans ?_
  unfold Translation.price
  apply le_min
  · exact pow_le_pow_left₀ (by positivity)
      (by linarith only [show baseRadius t ≤ 0.06494+6*t from min_le_left _ _]) _
  exact pow_le_pow_left₀ (by positivity)
    (by linarith only [show baseRadius t ≤ 0.79994 from min_le_right _ _]) _

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @contours_add
#check @split_law
#check @low_of_separate
#print axioms contours_add
#print axioms split_law
#print axioms low_of_separate
