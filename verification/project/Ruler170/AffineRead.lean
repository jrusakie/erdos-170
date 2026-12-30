module

public import Ruler170.AffineTerms

/-!
# Orienting the terms of the response
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Identity Identity.Terms

variable (s : Setting) (d : Localization.Data s.a s.b s.μ) (k : Tilt) (w : Corners s)

theorem r_eq (z : X) : read ((front s w).r k) z = (s.tests d k w).terms.r z :=
  (s.tests d k w).read_rr z

theorem q_eq (z : X) : read ((front s w).q k) z = (s.tests d k w).terms.q z :=
  (s.tests d k w).read_rq z

theorem r₂_eq (z : X) : read ((front s w).r₂ k) z = (s.tests d k w).terms.r₂ z := by
  rw [Front.r₂,read_right,r_eq s d k w]
  rfl

theorem l_eq (z : X) : read ((front s w).l k) z = (s.tests d k w).terms.l z := by
  rw [Front.l,read_sub,read_sub,read_smul,r₂_eq s d k w,q_eq s d k w,r_eq s d k w]
  rfl

theorem w₂_eq (z : X) : read ((front s w).w₂ k) z = (s.tests d k w).terms.w₂ z := by
  rw [Front.w₂,read_sub,q_eq s d k w,Terms.w₂]
  have E := congrArg (fun f : X →ₗ[ℝ] ℝ ↦ f z) (s.tests d k w).test
  exact congrArg (· - (s.tests d k w).terms.q z) E.symm

theorem neg_read (f : Test) (z : X) : read (-f) z = -read f z :=
  _root_.map_neg z.val f

theorem response_eq :
    s.β * read ((front s w).response k) s.R = (s.tests d k w).terms.response := by
  rw [Front.response,read_add,read_sub,neg_read,read_add,read_smul,read_both,read_right,
    read_right,w₂_eq s d k w,Terms.response,Rd₁,(s.tests d k w).terms.Y.map_add,
    (s.tests d k w).terms.Y.map_smul,smul_eq_mul]
  rfl

end Ruler170.Affine
#print axioms Ruler170.Affine.response_eq
