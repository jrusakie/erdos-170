module

public import Ruler170.ReserveDrift

/-! La pendiente en h entre el coste del salto y un resto cúbico. -/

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

theorem swing_mean (k : Tilt) :
    read (mean k.K (lowWave u)) u.H - 3.856257 * patchMean u k ≤ 0.345 * moment k := by
  let f := Borel.slice u.H (swing u)
  have E := upper_symmetric k.symm (Borel.good f) (k_int k
    (by fun_prop : Continuous (fun s : ℝ ↦ 0.345*s^2))) (by
      filter_upwards [k.band] with s h
      unfold f
      rcases le_total 0 s with p|p
      · obtain ⟨A,B⟩ := swing_side d (s := s) ⟨p,h.2⟩
        linarith only [A,B]
      obtain ⟨A,B⟩ := swing_side d (s := -s)
        ⟨neg_nonneg.mpr p,by linarith only [h.1]⟩
      rw [neg_neg] at B
      linarith only [A,B])
  unfold f at E
  rwa [← read_mean,swing,Means.sub,Means.smul,read_sub,read_smul,integral_const_mul] at E

theorem h_mono {f g : Test} (h : ∀ x ∈ Icc u.b 1, f.val x ≤ g.val x) :
    read f u.H ≤ read g u.H := by
  obtain ⟨_,Q⟩ := d.stationary
  rw [Front.H,signed_read,signed_read]
  refine integral_mono (Borel.product u.primal.integrable f)
    (Borel.product u.primal.integrable g) ?_
  intro x
  change u.h x * f.val x ≤ u.h x * g.val x
  by_cases a : x ∈ Icc u.b 1
  · exact mul_le_mul_of_nonneg_left (h _ a) (Q.1.nonneg _)
  rw [u.primal.off _ a,zero_mul,zero_mul]

theorem shoulder_bounds {l r e : ℝ} (R : Ramp u l r e) (k : Tilt) :
    3.13*(l/4*(moment k + 2*u.V) - 0.08*e) ≤ shoulder u k ∧
    shoulder u k ≤ 3.856257*(r/4*(moment k + 2*u.V) + 0.08*e) + 0.345*moment k := by
  obtain ⟨a,b⟩ := patch_bounds d R k
  unfold shoulder
  constructor
  · have L := h_mono d (f := (3.13:ℝ) • mean k.K (prob u)) (g := slope u k)
      (fun _ q ↦ shoulder_point d k q)
    rw [read_smul] at L
    exact (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 3.13)).trans L
  have H := h_mono d (f := slope u k) (g := mean k.K (lowWave u))
    (fun x q ↦ (slope_range d k x q).2)
  linarith only [b,swing_mean d k,H]

theorem shoulder_wide {k : Tilt} (h : Budget k u.V) :
    0 ≤ shoulder u k ∧ shoulder u k ≤ 60.4*u.V := by
  obtain ⟨a,b⟩ := shoulder_bounds d (ramp_wide d) k
  constructor <;> linarith only [a,b,h.top (law_pos d),law_pos d]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.swing_mean
#check @Reserve.shoulder_bounds
#check @Reserve.shoulder_wide
#print axioms Reserve.swing_mean
#print axioms Reserve.shoulder_bounds
#print axioms Reserve.shoulder_wide
