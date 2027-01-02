module

public import Ruler170.ShareConclusion

/-!
# Residual-free scalar and dual norm tests

The corner positions, the two directions and the profiles determine
the two coefficients before comparison with the residual. Each test
can be checked with upper bounds on a nonnegative supremum.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

open Ruler170.Reduction

namespace Profiles
variable {s : Setting} {k : Tilt} (p : Profiles k) (w : Corners s) (A : Axes)

structure Checks : Prop where
  envelope : ∀ t ∈ Ioo (0:ℝ) s.b, Translation.Enclosure s.fee t (gapScalar t w k)
  positive : ∀ t ∈ Icc s.b 1, 0.058 ≤ p.excessScalar t w
  low : ∀ t ∈ Ioo (0:ℝ) s.b,
    Shares.gap.price A (p.contour s (cutLeft t w) (cutRight s t)) ≤ Translation.price t
  high : ∀ t ∈ Icc s.b 1,
    Shares.excess.price A (p.contour s (excessLeft w t) (excessRight t s)) ≤ Smoothed.fixedPrice

variable (d : Localization.Data s.a s.b s.μ)

theorem gap_check (l : 0.62660077360 ≤ s.a) (h : hill w) (c : p.Checks w A) :
    (p.gapFamily w).InGap (s.tests d k w) A (s.components p.T) s.fee :=
  ⟨c.envelope,fun _ _ ↦ p.valid _ _ _,c.low,fun t a ↦ p.gap w d t l h a⟩

theorem excess_check (h : p.Even) (c : p.Checks w A) :
    (p.excessFamily w).InExcess (s.tests d k w) A (s.components p.T) :=
  ⟨c.positive,fun _ _ ↦ p.valid _ _ _,c.high,fun t a ↦ p.excess w d t h a⟩

def horizontal (s : Setting) := projected A.u (s.components p.T)
def vertical (s : Setting) := projected A.v (s.components p.T)

theorem charges {P : Grid} (l : 0.62660077360 ≤ s.a) (h : hill w) (e : p.Even)
    (c : p.Checks w A)
    (m : s.Estimates d w k p.T P (p.horizontal A s) (p.vertical A s)) :
    s.Charges P d w k p.T (p.horizontal A s) (p.vertical A s) :=
  s.charges_of_families d w A P p.match_H m _ _ (p.gap_check w A d l h c)
    (p.excess_check w A d e c)

end Profiles
end Ruler170.Shares
#print axioms Ruler170.Shares.Profiles.charges
