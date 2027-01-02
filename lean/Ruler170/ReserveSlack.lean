module

public import Ruler170.ReservePositive

/-! La holgura de la candidata, incluidos los dos puntos frontera. -/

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



def spanOne := Branches.closed (-1) 1

theorem span_int : Integrable spanOne.val :=
  (integrableOn_const (s := Icc (-1:ℝ) 1) (by simp)).integrable_indicator measurableSet_Icc

theorem span_eq : signed _ span_int = Borel.interval := by
  apply detect
  intro f
  rw [signed_read,Borel.interval,Borel.evaluate,← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change (Icc (-1:ℝ) 1).indicator (fun _ ↦ (1:ℝ)) x * f.val x =
    (Icc (-1:ℝ) 1).indicator f.val x
  by_cases a : x ∈ Icc (-1:ℝ) 1 <;> simp [a]

theorem flip_h (u : Front) : signed _ u.primal.integrable.comp_neg = flip u.H := by
  apply detect
  intro f
  rw [signed_read,reverse_read,Front.H,signed_read,← integral_neg_eq_self (fun x ↦ u.h x * (rev f).val x)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ congrArg (u.h (-x) * ·) (congrArg f.val (neg_neg x)).symm)

def sigma (u : Front) := u.a • (u.hT + rev u.hT) + u.phi - spanOne

theorem sigma_int (u : Front) : Integrable (sigma u).val :=
  (((u.primal.integrable.add u.primal.integrable.comp_neg).const_mul u.a).add u.phi_int).sub span_int

theorem sigma_eq (u : Front) : signed _ (sigma_int u) = u.S := by
  have E := u.primal.integrable.add u.primal.integrable.comp_neg
  refine (signed_sub ((E.const_mul u.a).add u.phi_int) span_int).trans ?_
  have T : signed _ (E.const_mul u.a) = u.a • signed _ E := signed_smul E u.a
  rw [signed_add (E.const_mul u.a) u.phi_int,T,
    signed_add u.primal.integrable u.primal.integrable.comp_neg,u.phi_eq,span_eq,flip_h]
  rfl

variable {B : Source} {u : Front} (d : Domain B u)
include d

theorem sigma_nn (t : ℝ) : 0 ≤ (sigma u).val t := by
  obtain ⟨_,S⟩ := d.stationary
  rw [sigma,sub_val,add_val,scale_val,add_val,Shift.phi_eq]
  change 0 ≤ u.a*(u.h t + u.h (-t)) + Ruler170.phi u.h t -
    (Icc (-1:ℝ) 1).indicator (fun _ ↦ (1:ℝ)) t
  by_cases a : t ∈ Icc (-1:ℝ) 1
  · rw [indicator_of_mem a]
    linarith only [S.1.profile.density_lower (Profile.window S.1.atom (axis_bounds S.1.start).1) a]
  rw [indicator_of_notMem a,sub_zero]
  exact add_nonneg (mul_nonneg S.1.atom_pos.le (add_nonneg (S.1.nonneg _) (S.1.nonneg _)))
    (integral_nonneg fun _ ↦ mul_nonneg (S.1.nonneg _) (S.1.nonneg _))

theorem positive_S : Positive u.S := by
  intro f h
  rw [← sigma_eq,signed_read]
  exact integral_nonneg fun x ↦ mul_nonneg (sigma_nn d x) (h x)

theorem positive_P₁ : Positive u.P₁ :=
  ((positive_S d).avg u.law).plus
    (((Positive.measure u.law).avg u.law).mul (sq_nonneg u.A))

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.sigma_eq
#check @Reserve.sigma_nn
#check @Reserve.positive_P₁
#print axioms Reserve.sigma_eq
#print axioms Reserve.sigma_nn
#print axioms Reserve.positive_P₁
