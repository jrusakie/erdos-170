module

public import Ruler170.ReserveLinearBase

/-! Área de la parte inicial de h, incluidos los desplazamientos por leyes con átomos. -/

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



open Gap

def early (u : Front) := Borel.slice u.H (stepBelow u.b)
def patchMean (u : Front) (k : Tilt) := read (mean k.K (prob u)) u.H

structure Ramp (u : Front) (l r e : ℝ) : Prop where
  lo : 0 ≤ l
  hi : 0 ≤ r
  tiny : e ∈ Icc (0:ℝ) 1e-8
  band : ∀ x ∈ Icc u.b (u.b+0.16), l*(x-u.b)-e ≤ u.h x ∧ u.h x ≤ r*(x-u.b)+e

theorem early_at (u : Front) (t : ℝ) :
    (early u).val t = ∫ y in Icc u.b (u.b+t), u.h y := by
  rw [early,Front.H,left_eval,integral_Icc_eq_integral_Ioc,← integral_Ico_eq_integral_Ioc,
    ← integral_indicator measurableSet_Ico]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  change u.h y * (stepBelow u.b).val (y-t) = _
  rw [stepBelow_eq]
  by_cases a : y ∈ Ico u.b (u.b+t)
  · rw [indicator_of_mem a,ite_eq_left (by linarith only [a.2]),mul_one]
  rw [indicator_of_notMem a]
  rcases le_or_gt u.b y with p|p
  · have F : u.b+t ≤ y := le_of_not_gt (fun h ↦ a ⟨p,h⟩)
    rw [ite_eq_right (not_lt.mpr (by linarith only [F])),mul_zero]
  rw [u.primal.off y (fun h ↦ p.not_ge h.1),zero_mul]

theorem early_off (u : Front) {t : ℝ} (q : 0 ≤ t) : (early u).val (-t) = 0 := by
  rw [early_at,integral_Icc_eq_integral_Ioc,
    Ioc_eq_empty_of_le (by linarith only [q]),setIntegral_empty]

theorem ramp_int {a t : ℝ} (q : 0 ≤ t) (l e : ℝ) :
    (∫ y in Icc a (a+t), l*(y-a)+e) = l*t^2/2 + e*t := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (le_add_of_nonneg_right q),
    intervalIntegral.integral_add ((by fun_prop : Continuous (fun y ↦ l*(y-a))).intervalIntegrable _ _)
      intervalIntegrable_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _) intervalIntegrable_const,
    integral_id,intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
  ring

variable {u : Front} {l r e : ℝ}

theorem Ramp.early (R : Ramp u l r e) {t : ℝ} (q : t ∈ Icc (0:ℝ) 0.16) :
    l*t^2/2 - e*0.16 ≤ (Reserve.early u).val t ∧
    (Reserve.early u).val t ≤ r*t^2/2 + e*0.16 := by
  have I (c a : ℝ) : IntegrableOn (fun y ↦ c*(y-u.b)+a) (Icc u.b (u.b+t)) :=
    (by fun_prop : Continuous (fun y ↦ c*(y-u.b)+a)).integrableOn_Icc
  have F (x : ℝ) (h : x ∈ Icc u.b (u.b+t)) : x ∈ Icc u.b (u.b+0.16) :=
    ⟨h.1,by linarith only [h.2,q.2]⟩
  have H := setIntegral_mono_on (I l (-e)) u.primal.integrable.integrableOn measurableSet_Icc
    (fun x h ↦ (R.band x (F x h)).1)
  have J := setIntegral_mono_on u.primal.integrable.integrableOn (I r e) measurableSet_Icc
    (fun x h ↦ (R.band x (F x h)).2)
  rw [ramp_int q.1] at H J
  rw [early_at]
  constructor <;> linarith only [H,J,mul_le_mul_of_nonneg_left q.2 R.tiny.1]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.early_at
#check @Reserve.early_off
#check @Reserve.ramp_int
#check @Reserve.Ramp.early
#print axioms Reserve.early_at
#print axioms Reserve.early_off
#print axioms Reserve.ramp_int
#print axioms Reserve.Ramp.early
