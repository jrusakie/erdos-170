module

public import Ruler170.AffineLeft

/-!
# Centered profiles in the remaining pairing

The cutoff at 1.2 keeps the high profile integrable. The actual
contour samples the centered functions only on (0,1.16].
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

namespace Front
variable (u : Front) (k : Tilt)

def zeta := right u.P u.W - Borel.both u.H u.Y
def cross := u.hT + u.a • u.pT

def center (f : Test) : Test := by
  let g := f - fixed (f.val u.b)
  refine ⟨(Icc u.b 1.2).indicator g.val,(good g).meas.indicator measurableSet_Icc,?_⟩
  obtain ⟨c,h⟩ := (good g).bdd
  refine ⟨c,fun x ↦ ?_⟩
  by_cases a : x ∈ Icc u.b 1.2
  · rw [indicator_of_mem a]
    exact h x
  rw [indicator_of_notMem a,abs_zero]
  exact (abs_nonneg _).trans (h x)

theorem center_int (f : Test) : Integrable (u.center f).val :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    ((good (f - fixed (f.val u.b))).integrable _)

def Z₁ := u.center u.zeta
def X₁ := u.center u.cross
def loA := mean u.law u.Z₁ - u.Z₁
def hiA := mean u.law u.X₁ - u.X₁

theorem hiA_int : Integrable u.hiA.val :=
  (Switch.integrable u.law (u.center_int u.cross)).sub (u.center_int u.cross)

def pairA : Pairing := ⟨u.loA,u.hiA,u.hiA_int⟩
def debt := u.main k - u.β • u.pairA.charge u.b k
def due := target u.V u.β - u.constant k

end Front
end Ruler170.Affine
#print axioms Ruler170.Affine.Front.hiA_int
