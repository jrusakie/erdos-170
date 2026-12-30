module

public import Ruler170.AffineCertificate

/-!
# All three affine estimates with their zero-variance cases
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

namespace Certificate
variable {s : Setting} {w : Corners s} {k : Tilt} {p : Profiles k}
    (h : Certificate (front s w) p) (d : Localization.Data s.a s.b s.μ)
include h

theorem principal : target s.V s.β - |s.β| * linearPrice s.V * √(s.energy k) ≤
    (s.tests d k w).core := by
  obtain ⟨m,l,r⟩ := h.core
  have E : Bounded p s.b m (linearPrice s.V) := l
  have P := E.bound d w (lin_pos _)
  have L := mul_le_mul_of_nonneg_left P (abs_nonneg s.β)
  rw [← abs_mul] at L
  have B : Lower (shape s) s.A ((front s w).main k - s.β • m)
      (target s.V s.β - (front s w).constant k) := r
  have R := B.bound
  rw [minus,scale] at R
  rw [← core_eq s d k w]
  linarith only [R,(abs_le.mp L).1]

theorem direct : (s.tests d k w).Direct (s.energy k) := by
  have C : Bounded p s.b ((front s w).ell k) (ellPrice s.V) := h.ell
  have F : Bounded p s.b ((front s w).force k) (forcePrice s.V) := h.force
  have E := C.bound d w (ell_pos _)
  have P := F.bound d w (force_pos _)
  have R := h.principal d
  rw [ell_eq s d k w] at E
  rw [force_eq s d k w] at P
  unfold Smoothed.Direct
  by_cases z : s.V = 0
  · rw [ite_eq_left z]
    rw [target,ite_eq_left z,linearPrice,z,sqrt_zero,mul_zero,mul_zero,zero_mul,sub_zero] at R
    rw [ellPrice,ite_eq_left z,zero_mul,abs_nonpos_iff] at E
    rw [forcePrice,ite_eq_left z] at P
    exact ⟨R,E,P⟩
  rw [ite_eq_right z]
  rw [target,ite_eq_right z,linearPrice] at R
  rw [ellPrice,ite_eq_right z] at E
  rw [forcePrice,ite_eq_right z] at P
  exact ⟨by linarith only [R],E,P⟩

end Certificate
end Ruler170.Affine
#print axioms Ruler170.Affine.Certificate.direct
