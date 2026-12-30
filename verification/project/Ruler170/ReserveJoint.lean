module

public import Ruler170.ReserveParity

/-! El promedio de las dos orientaciones usa la misma ley en todos los puntos del filtro. -/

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

theorem pp_mean {k : Tilt} {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u) :
    |read (u.U k) (pp u) - read u.W (pp u)| ≤ 288*moment k := by
  let f := Borel.slice u.P (right u.P u.W)
  have E := compress k.symm probReal_univ (Borel.good f)
    (k_int k (by fun_prop : Continuous (fun z : ℝ ↦ 576*z^2))) (f.val 0) (by
      filter_upwards [k.band] with z hz
      have g := pp_second d (z := z) (abs_le.mpr hz)
      rwa [Shift.second,zero_add,zero_sub] at g)
  rw [Front.U,pp,← read_right,Switch.swap,read_mean,← read_right u.P u.W]
  unfold f at E
  rw [integral_const_mul,slice_base] at E
  unfold Gap.moment
  linarith only [E]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem inner_diff (f : Test) {C B s : ℝ} (q : |s| ≤ 0.11)
    (H : ∀ t : ℝ, |t| ≤ 0.16 → |Shift.second f.val 0 t| ≤ C*t^2+B) :
    |(∫ z, f.val (z+s) ∂u.law) + (∫ z, f.val (z+ -s) ∂u.law) - 2*f.val 0| ≤
      C*(s^2+2*u.V)+B := by
  have I (r : ℝ) : Good (fun z ↦ f.val (z+r)) :=
    (Borel.good f).comp (measurable_id.add measurable_const)
  have J : Integrable (fun z ↦ f.val (z+s)+f.val (-z+ -s)) u.law :=
    ((I s).integrable _).add (((I (-s)).comp measurable_neg).integrable _)
  have Q : ‖∫ z, f.val (z+s)+f.val (-z+ -s)-2*f.val 0 ∂u.law‖ ≤
      ∫ z, C*(z+s)^2+B ∂u.law := by
    refine norm_integral_le_of_norm_le (law_int d (by fun_prop)) ?_
    filter_upwards [d.support] with z hz
    have e := H (z+s) ((abs_add_le ..).trans
      (by linarith only [(abs_lt.mpr hz : |z| < 1/20),q]))
    rw [norm_eq_abs,← neg_add]
    rwa [Shift.second,zero_add,zero_sub] at e
  have S := tilted_quart d s C 0
  simp only [quart,zero_mul,add_zero] at S
  rw [norm_eq_abs,integral_sub J (integrable_const _),
    integral_add ((I s).integrable _) (show Integrable (fun z ↦ f.val (-z+ -s)) u.law from
      ((I (-s)).comp measurable_neg).integrable _),flip_integ d.even (I (-s)),integral_const,
    d.mass,one_smul,integral_add (law_int d (by fun_prop)) (integrable_const _),S,
    integral_const,d.mass,one_smul] at Q
  linarith only [Q]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.pp_mean
#check @Reserve.inner_diff
#print axioms Reserve.pp_mean
#print axioms Reserve.inner_diff
