module

public import Ruler170.AffineWindows

/-!
# Dual price tests with the initial law as the only distributional input
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Reduction

def fee (v : ℝ) : ℝ := if Assembly.cut 358 ≤ v then 0.00044696 else 0.00021847

structure Windows (u : Front) {k : Tilt} (p : Profiles k) (B : Axes) : Prop where
  envelope : ∀ t ∈ Ioo (0:ℝ) u.b, Translation.Enclosure (fee u.V) t (u.gapValue k t)
  positive : ∀ t ∈ Icc u.b 1, 0.058 ≤ u.excessValue k p.width t
  low : ∀ t ∈ Ioo (0:ℝ) u.b,
    Shares.gap.price B (contours p u.b (u.first t) (u.second t)) ≤ Translation.price t
  high : ∀ t ∈ Icc u.b 1,
    Shares.excess.price B (contours p u.b (u.third t) (u.fourth t)) ≤ Smoothed.fixedPrice

theorem scalar_eq (s : Setting) (w : Corners s) (k : Tilt) (t : ℝ) :
    (front s w).gapValue k t = gapScalar t w k := rfl

theorem scalar_end (s : Setting) (w : Corners s) {k : Tilt} (p : Profiles k) (t : ℝ) :
    (front s w).excessValue k p.width t = p.excessScalar t w := rfl

theorem Windows.transfer {s : Setting} {w : Corners s} {k : Tilt} {p : Profiles k} {A : Axes}
    (c : Windows (front s w) p A) : p.Checks w A :=
  ⟨c.envelope,c.positive,c.low,c.high⟩

end Ruler170.Affine
#print axioms Ruler170.Affine.Windows.transfer
