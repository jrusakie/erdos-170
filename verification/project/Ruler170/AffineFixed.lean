module

public import Ruler170.AffineRead

/-!
# The four parts of the constant coefficient
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Identity Identity.Terms

variable (s : Setting) (d : Localization.Data s.a s.b s.μ) (k : Tilt) (w : Corners s)

theorem TW_eq : (front s w).TW k =
    (s.tests d k w).terms.TW flip Borel.interval s.S := by
  rw [Front.TW,q_eq s d k w,Terms.TW,(s.tests d k w).test]
  rfl

theorem KK_eq : (front s w).KKterm k = (s.tests d k w).terms.KK s.KK := by
  rw [Front.KKterm,Terms.KK,(s.tests d k w).atom,(s.tests d k w).test]
  rfl

theorem A_eq : (front s w).A₁ k = (s.tests d k w).terms.A₁ := by
  rw [Front.A₁,r_eq s d k w,q_eq s d k w,l_eq s d k w]
  rfl

theorem B_eq : (front s w).B₂ k = (s.tests d k w).terms.B₂ := by
  rw [Front.B₂,q_eq s d k w]
  rfl

end Ruler170.Affine
#print axioms Ruler170.Affine.B_eq
