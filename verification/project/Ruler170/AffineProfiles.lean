module

public import Ruler170.AffineReverse

/-!
# Explicit high coefficients of the first and third pairings
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

namespace Switch
variable {f : Test} (h : Integrable f.val)

theorem signed_eq (x : X) :
    signed _ (int h (flip x)) = corr x (signed _ h) := by
  apply detect
  intro g
  rw [← read_right,signed_read,signed_read]
  exact change h x g

theorem mean_signed (μ : Measure ℝ) [IsFiniteMeasure μ] (a : μ.map Neg.neg = μ) :
    signed _ (integrable μ h) = corr (lift μ) (signed _ h) := by
  have E := signed_eq h (lift μ)
  have R := (reverse_lift μ).trans (lift_eq a)
  rw [R] at E
  exact E

end Switch

namespace Front
variable (u : Front)

def hT : Test := ⟨u.h,u.primal.meas,u.primal.bdd⟩
def pT : Test := ⟨u.p,u.slope.meas,u.slope.bdd⟩
def phi := right (flip u.H) u.hT
def eta := right (flip u.P) u.pT
def hiL := u.phi - mean u.law u.phi
def hiF := mean u.law u.pT + u.eta

theorem phi_int : Integrable u.phi.val :=
  Switch.int (f := u.hT) u.primal.integrable _

theorem eta_int : Integrable u.eta.val :=
  Switch.int (f := u.pT) u.slope.integrable _

theorem hiL_int : Integrable u.hiL.val :=
  u.phi_int.sub (Switch.integrable u.law (f := u.phi) u.phi_int)

theorem hiF_int : Integrable u.hiF.val :=
  (Switch.integrable u.law (f := u.pT) u.slope.integrable).add u.eta_int

theorem phi_eq : signed _ u.phi_int = corr u.H u.H :=
  Switch.signed_eq (f := u.hT) u.primal.integrable _

theorem eta_eq : signed _ u.eta_int = corr u.P u.P :=
  Switch.signed_eq (f := u.pT) u.slope.integrable _

theorem hiL_eq (h : u.law.map Neg.neg = u.law) : signed _ u.hiL_int = u.P₀ := by
  refine (signed_sub u.phi_int (Switch.integrable u.law (f := u.phi) u.phi_int)).trans ?_
  rw [Switch.mean_signed u.phi_int u.law h,u.phi_eq]
  rfl

theorem hiF_eq (h : u.law.map Neg.neg = u.law) : signed _ u.hiF_int = u.U₂ := by
  refine (signed_add (Switch.integrable u.law (f := u.pT) u.slope.integrable) u.eta_int).trans ?_
  rw [Switch.mean_signed (f := u.pT) u.slope.integrable u.law h,u.eta_eq]
  rfl

end Front
end Ruler170.Affine
#print axioms Ruler170.Affine.Front.hiL_eq
