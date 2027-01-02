module

public import Ruler170.AffineProfiles

/-!
# The two low coefficients and the cancellation of the atom

A constant survives averaging by the normalized difference law. The
terms involving the atom cancel before the norm estimate.
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

namespace Front
variable (u : Front) (k : Tilt)

def loL := mean u.law (right u.H u.W) - right u.H u.W
def loF := mean u.law u.Y + Borel.both u.P u.Y

theorem loL_eq (a : u.law.real univ = 1) :
    mean k.K u.loL = -u.l k := by
  unfold loL l r₂ q r F U
  rw [Switch.plus, Switch.smul, Switch.zero]
  change _ = -(mean u.law (fixed 1 - (u.a • mean k.K u.W +
    right u.H (mean k.K u.W))) - u.a • (mean k.K u.W - mean u.law (mean k.K u.W)) - _)
  rw [Means.sub,Means.exchange,← Switch.swap,Means.sub,Switch.const u.law a,
    Means.add,Means.smul,smul_sub]
  abel

theorem loF_eq :
    mean k.K u.loF = right u.J (u.Z k) + Borel.both u.P (u.Z k) := by
  rw [loF,Z,Means.add,Means.exchange,Switch.commute k.K k.symm]
  rfl

theorem density_neg (b : ℝ) (f : Test) : density b (-f) = -density b f := by
  apply detect
  intro g
  change read g (density b (-f)) = -read g (density b f)
  rw [density,density,signed_read,signed_read,← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  by_cases a : x ∈ Icc b 1
  · rw [indicator_of_mem a,indicator_of_mem a,← neg_mul]
    rfl
  · simp [indicator_of_notMem a]

def pairL : Pairing := ⟨u.loL,u.hiL,u.hiL_int⟩
def pairF : Pairing := ⟨u.loF,u.hiF,u.hiF_int⟩

theorem force_eq (h : u.law.map Neg.neg = u.law) :
    u.pairF.charge u.b k = u.force k := by
  change density _ (mean k.K u.loF) + cost _ _ (signed _ u.hiF_int) = _
  rw [u.loF_eq,u.hiF_eq h,force,add_comm]

theorem ell_eq (h : u.law.map Neg.neg = u.law) (a : u.law.real univ = 1) :
    u.pairL.charge u.b k = u.ell k := by
  change density _ (mean k.K u.loL) + cost _ _ (signed _ u.hiL_int) = _
  rw [u.loL_eq k a,density_neg,u.hiL_eq h,ell]
  apply detect
  intro g
  rw [Affine.add,minus]
  change -read g (density _ _) + _ = _
  ring

end Front
end Ruler170.Affine
#print axioms Ruler170.Affine.Front.ell_eq
