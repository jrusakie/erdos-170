module

public import Ruler170.ReserveJump

/-! El núcleo inclinado se refleja al pasar de los tests a las densidades. -/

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

def reflectH := k.H.map Neg.neg

instance : IsFiniteMeasure (reflectH k) := by unfold reflectH; infer_instance

open scoped NNReal

theorem dominated : reflectH k ≤ (1.3:ℝ≥0) • k.K := by
  have E := Measure.map_mono k.dom measurable_neg
  rw [Measure.map_smul,k.symm] at E
  · exact E
  exact measurable_neg.aemeasurable

theorem confined : ∀ᵐ z ∂reflectH k, z ∈ Icc (-0.11:ℝ) 0.11 :=
  ae_mono (dominated k) (Measure.ae_smul_measure k.band _)

theorem cost_density (b : ℝ) {f : Test} (h : Integrable f.val) :
    Affine.cost b k (signed _ h) =
      density b (acting b (mean (reflectH k) f)) := by
  have F := Switch.signed_eq h (lift k.H)
  rw [reverse_lift] at F
  rw [Affine.cost,← F]
  apply detect
  intro g
  change read (acting b g) (signed _ (Switch.integrable (reflectH k) h)) = _
  rw [density,signed_read,signed_read]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change (mean (reflectH k) f).val x * (mask b x * g.val x) =
    (Icc b 1).indicator (fun t ↦ mask b t * (mean (reflectH k) f).val t) x * g.val x
  by_cases a : x ∈ Icc b 1
  · rw [indicator_of_mem a]
    ring
  rw [indicator_of_notMem a,mask,indicator_of_notMem a]
  ring

def slope := lowerSlope u k + acting u.b (mean (reflectH k) (upWave u))

theorem slope_eq (h : u.law.map Neg.neg = u.law) :
    slopeDebt u k = density u.b (slope u k) := by
  rw [slopeDebt,upper_eq u h,cost_density k u.b (up_int u)]
  exact ((cutMap u.b).map_add _ _).symm

theorem slope_at {x : ℝ} (h : x ∈ Icc u.b 1) :
    (slope u k).val x = (mean k.K (lowWave u)).val x +
      Borel.weight u.b x * (mean (reflectH k) (upWave u)).val x := by
  rw [slope,lower_eq,add_val]
  change _ + mask u.b x * _ = _
  rw [mask,indicator_of_mem h]

theorem better (h : u.law.map Neg.neg = u.law) :
    u.debt k = density u.b (u.r₂ k + u.β • slope u k) + Affine.cost u.b k u.P₁ := by
  rw [split_debt,slope_eq u k h,fixedDebt,add_right_comm]
  exact congrArg (· + Affine.cost u.b k u.P₁)
    ((show density u.b (u.r₂ k + u.β • slope u k) = _ from
      ((cutMap u.b).map_add (u.r₂ k) (u.β • slope u k)).trans
        (congrArg ((cutMap u.b) (u.r₂ k) + ·) ((cutMap u.b).map_smul u.β (slope u k)))).symm)

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.dominated
#check @Reserve.cost_density
#check @Reserve.slope_eq
#check @Reserve.slope_at
#check @Reserve.better
#print axioms Reserve.dominated
#print axioms Reserve.cost_density
#print axioms Reserve.slope_eq
#print axioms Reserve.slope_at
#print axioms Reserve.better
