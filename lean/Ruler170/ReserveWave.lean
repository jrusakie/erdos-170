module

public import Ruler170.ReserveResult

/-! Las dos densidades de la pendiente antes de aplicar el corte y el núcleo inclinado. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Reserve
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact



variable (u : Front) (k : Tilt)

def tau := right (flip u.H) u.pT + right (flip u.P) u.hT

theorem tau_val (x : ℝ) : (tau u).val x =
    Stationary.corr u.h u.p x + Stationary.corr u.p u.h x := by
  exact congrArg₂ (· + ·) (AtZero.reverse_eval (f := u.hT) u.primal.integrable u.pT x)
    (AtZero.reverse_eval (f := u.pT) u.slope.integrable u.hT x)

theorem tau_int : Integrable (tau u).val :=
  (Switch.int (f := u.pT) u.slope.integrable (flip u.H)).add
    (Switch.int (f := u.hT) u.primal.integrable (flip u.P))

theorem tau_eq : signed _ (tau_int u) = Borel.corr u.H u.P + Borel.corr u.P u.H := by
  refine (signed_add (Switch.int (f := u.pT) u.slope.integrable (flip u.H))
    (Switch.int (f := u.hT) u.primal.integrable (flip u.P))).trans ?_
  rw [Switch.signed_eq (f := u.pT) u.slope.integrable,
    Switch.signed_eq (f := u.hT) u.primal.integrable]
  rfl

theorem cross_int : Integrable u.cross.val :=
  u.primal.integrable.add (u.slope.integrable.const_mul u.a)

theorem cross_measure : signed _ (cross_int u) = u.H + u.a • u.P := by
  refine (signed_add u.primal.integrable (u.slope.integrable.const_mul u.a)).trans ?_
  exact congrArg (u.H + ·) (signed_smul u.slope.integrable u.a)

def upWave := mean u.law u.cross + tau u - u.hiA
def lowWave := mean u.law (u.a • u.Y - u.W) - u.zeta - u.loA

theorem up_int : Integrable (upWave u).val :=
  ((Switch.integrable u.law (cross_int u)).add (tau_int u)).sub u.hiA_int

theorem upper_eq (h : u.law.map Neg.neg = u.law) :
    upperSlope u = signed _ (up_int u) := by
  have P := Switch.integrable u.law (cross_int u)
  symm
  refine (signed_sub (P.add (tau_int u)) u.hiA_int).trans ?_
  rw [signed_add P (tau_int u),tau_eq,Switch.mean_signed (cross_int u) u.law h,cross_measure]
  rfl

theorem lower_eq : lowerSlope u k = mean k.K (lowWave u) := by
  have E : u.w₂ k = mean u.law (mean k.K u.W) := by
    rw [Front.w₂,Front.q,sub_sub_cancel]
    rfl
  rw [lowerSlope,Front.response,E,Front.U,Front.Z,lowWave,Front.zeta,
    Switch.swap k.K u.P,Switch.commute k.K k.symm]
  change -mean u.law (mean k.K u.W) - mean k.K (right u.P u.W) +
    (u.a • mean u.law (mean k.K u.Y) + mean k.K (Borel.both u.H u.Y)) - mean k.K u.loA = _
  simp only [Means.sub,Means.smul,Means.exchange u.law k.K]
  abel

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.tau_val
#check @Reserve.upper_eq
#check @Reserve.lower_eq
#print axioms Reserve.tau_val
#print axioms Reserve.upper_eq
#print axioms Reserve.lower_eq
