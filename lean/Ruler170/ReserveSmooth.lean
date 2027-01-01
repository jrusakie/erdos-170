module

public import Ruler170.ReserveSlide

/-! Una cota homogénea en la varianza para la parte regular de primer orden. -/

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

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem probe_second {s z : ℝ} (m : |s|+|z| ≤ 0.16) :
    |Shift.second (probe u).val s z| ≤ 172.21*z^2 := by
  have E := abs_le.mp (hw_second d m)
  have F := abs_le.mp (hp_second d m)
  have G := abs_le.mp (productY_second d m)
  simp only [probe,Shift.second,add_val,sub_val] at E F G ⊢
  exact abs_le.mpr ⟨by linarith only [E.1,F.2,G.1],by linarith only [E.2,F.1,G.2]⟩

theorem smooth_inner {s : ℝ} (q : |s| ≤ 0.11) :
    |(probe u).val s - (∫ z, (probe u).val (z+s) ∂u.law)| ≤ 172.21*u.V := by
  have H : Good (fun z ↦ (probe u).val (z+s)) :=
    (Borel.good _).comp (measurable_id.add measurable_const)
  have E := compress d.even d.mass H
    (law_int d (by fun_prop : Continuous (fun z : ℝ ↦ 172.21*z^2))) ((probe u).val s) (by
      filter_upwards [d.support] with z hz
      rw [add_comm z,neg_add_eq_sub]
      exact probe_second d (by linarith only [q,(abs_lt.mpr hz : |z| < 1/20)]))
  rw [integral_const_mul,d.moment,abs_sub_comm] at E
  linarith only [E]

theorem smooth_wide (k : Tilt) : |smoothPart u k| ≤ 172.21*u.V := by
  rw [smooth_eq u k d.mass,
    ← integral_sub ((Borel.good (probe u)).integrable _) ((sums_good u.law (probe u)).integrable _),
    ← norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (μ := k.K) (172.21*u.V)) ?_).trans_eq ?_
  · filter_upwards [k.band] with s h
    rw [norm_eq_abs]
    exact smooth_inner d (abs_le.mpr h)
  rw [integral_const,probReal_univ,one_smul]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.probe_second
#check @Reserve.smooth_inner
#check @Reserve.smooth_wide
#print axioms Reserve.probe_second
#print axioms Reserve.smooth_inner
#print axioms Reserve.smooth_wide
