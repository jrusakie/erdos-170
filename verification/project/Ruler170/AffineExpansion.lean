module

public import Ruler170.AffineFixed

/-!
# Exact affine expansion of the three cluster quantities

None of these equalities divides by the shift, variance or energy.
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Identity Identity.Terms

variable (s : Setting) (d : Localization.Data s.a s.b s.μ) (k : Tilt) (w : Corners s)

theorem ell_eq : read (residual s) ((front s w).ell k) = (s.tests d k w).terms.ell := by
  change read (residual s) (cost s.b k (front s w).P₀ - density s.b ((front s w).l k)) = _
  rw [minus,high,low,l_eq s d k w,sub_eq_neg_add]
  rfl

theorem force_eq : read (residual s) ((front s w).force k) = (s.tests d k w).force := by
  change read (residual s) (cost s.b k (front s w).U₂ +
    density s.b (right (front s w).J ((front s w).Z k) + Borel.both (front s w).P
      ((front s w).Z k))) = _
  rw [add,high,low,read_add,read_right,read_both,Smoothed.force,Rd₂,
    (s.tests d k w).terms.Y.map_add]
  rfl

theorem linear_eq :
    read (residual s) ((front s w).main k) = (s.tests d k w).terms.r₂ s.R +
      (s.tests d k w).terms.response + ((s.tests d k w).terms.L (s.tests d k w).terms.P₁ +
      s.β * (s.tests d k w).terms.L (s.tests d k w).terms.ρ) := by
  change read (residual s) (density s.b ((front s w).r₂ k + s.β • (front s w).response k) +
    cost s.b k ((front s w).P₁ + s.β • (front s w).ρ)) = _
  rw [add,low,read_add,read_smul,r₂_eq s d k w,response_eq s d k w,high,add,scale]
  rfl

theorem core_eq : (front s w).constant k + read (residual s) ((front s w).main k) =
    (s.tests d k w).core := by
  rw [Front.constant,TW_eq s d k w,KK_eq s d k w,A_eq s d k w,B_eq s d k w,
    r₂_eq s d k w,linear_eq s d k w,Smoothed.core,Terms.D,(s.tests d k w).terms.r₂.map_add,
    (s.tests d k w).terms.r₂.map_smul,smul_eq_mul]
  have B : (front s w).β = s.β := rfl
  have P : (front s w).P = (s.tests d k w).terms.p := rfl
  have U : (s.tests d k w).terms.β = s.β := rfl
  have H : (s.tests d k w).terms.d = s.R := rfl
  rw [B,P,U,H]
  ring

end Ruler170.Affine
#print axioms Ruler170.Affine.core_eq
