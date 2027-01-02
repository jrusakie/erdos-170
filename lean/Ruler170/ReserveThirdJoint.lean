module

public import Ruler170.ReservePulse

/-! Control cúbico del segundo incremento par. -/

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


variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem pulse_third {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.01) :
    |pulse u (2*t) - 4*pulse u t| ≤ 100*t^3 := by
  have B (s r : ℝ) (l : 1-t ≤ s) (h : r ≤ 1+t) (e : r-s = t) :
      |∫ x in s..r, Shift.second u.W.val x t| ≤ 50*t^3 := by
    have q : s ≤ r := by linarith only [e,ht.1]
    rw [intervalIntegral.integral_of_le q,← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top (C := 50*t^2)
      (fun x hx ↦ ?_)).trans ?_
    · rw [norm_eq_abs]
      exact end_curve d ht ⟨l.trans hx.1.le,hx.2.trans h⟩
    rw [Real.volume_real_Ioc_of_le q,e]
    exact le_of_eq (by ring)
  rw [pulse_double]
  refine (abs_sub _ _).trans ?_
  linarith only [B 1 (1+t) (by linarith only [ht.1]) le_rfl (by ring),
    B (1-t) 1 le_rfl (by linarith only [ht.1]) (by ring)]

theorem joint_third {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.01) :
    |(delta u (joint u)).val (2*t) - 4*(delta u (joint u)).val t| ≤ 149*t^3 := by
  rw [joint_formula (extended d),joint_formula (extended d),abs_le]
  constructor <;> linarith only [abs_le.mp (pair_third d ht),abs_le.mp (pulse_third d ht)]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.pulse_third
#check @Reserve.joint_third
#print axioms Reserve.pulse_third
#print axioms Reserve.joint_third
