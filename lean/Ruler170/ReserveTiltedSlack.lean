module

public import Ruler170.ReserveBelt

/-! Cargo de p contra la holgura. Se paga en la única orientación no nula. -/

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

def frontP (u : Front) := acting u.b u.pT

def tiltSlack (u : Front) (k : Tilt) := read (mean k.H (frontP u)) (u.K u.S)

theorem frontP_off (u : Front) (x : ℝ) (h : x < u.b) : (frontP u).val x = 0 := by
  change mask u.b x * u.p x = 0
  rw [u.slope.off _ (fun j ↦ h.not_ge j.1),mul_zero]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem frontP_box (x : ℝ) (q : x ∈ Icc u.b 0.3202) :
    0 ≤ (frontP u).val x ∧ |(frontP u).val x| ≤ 0.105 * 5.284 := by
  change 0 ≤ mask u.b x * u.p x ∧ |mask u.b x * u.p x| ≤ _
  refine ⟨mul_nonneg (mask_pos ..) (left_pos d q),?_⟩
  obtain ⟨_,S⟩ := d.stationary
  rw [abs_mul]
  refine mul_le_mul ?_ (S.p_top d.variation x) (abs_nonneg _) (by norm_num)
  rw [abs_of_nonneg (mask_pos ..),mask,indicator_of_mem
    (show x ∈ Icc u.b 1 from ⟨q.1,q.2.trans (by norm_num)⟩),Borel.weight]
  linarith only [exp_le_exp.mpr (show 4*(x-u.b) ≤ 4*0.1602 by
    linarith only [q.2,(begin_bound d).1]),Wide.br1602.up.2]

theorem frontP_nn {t : ℝ} (h : |t| ≤ 0.16) : 0 ≤ (Borel.slice u.S (frontP u)).val t := by
  rw [← sigma_eq,left_eval]
  apply integral_nonneg
  intro y
  change 0 ≤ (sigma u).val y * (frontP u).val (y-t)
  rcases le_or_gt u.b y with l|l
  · rw [sigma_right d l,zero_mul]
  refine mul_nonneg (sigma_nn d y) ?_
  rcases le_or_gt u.b (y-t) with g|g
  · exact (frontP_box d _ ⟨g,by linarith only [l,(abs_le.mp h).1,(begin_bound d).2]⟩).1
  rw [frontP_off u _ g]

theorem tiltSlack_bounds (k : Tilt) :
    0 ≤ tiltSlack u k ∧ tiltSlack u k ≤ 0.462*(moment k + 2*u.V) := by
  let f := Borel.slice u.S (mean u.law (frontP u))
  have N : ∀ s ∈ Icc (-0.11:ℝ) 0.11, 0 ≤ f.val s := by
    intro s h
    dsimp only [f]
    rw [slice_mean]
    apply integral_nonneg_of_ae
    filter_upwards [d.support] with z hz
    exact frontP_nn d (abs_le.mpr ⟨by linarith only [hz.1,h.1],by linarith only [hz.2,h.2]⟩)
  rw [tiltSlack,Front.K,← read_right,Front.J]
  change 0 ≤ read (mean u.law (mean k.H (frontP u))) u.S ∧
    read (mean u.law (mean k.H (frontP u))) u.S ≤ _
  rw [Means.exchange, read_mean]
  refine ⟨integral_nonneg_of_ae (k.support.mono N),?_⟩
  have E := integral_mono_measure k.dom (Measure.ae_smul_measure (k.band.mono N) _)
    ((Borel.good f).integrable k.K).smul_measure_nnreal
  rw [integral_smul_nnreal_measure, NNReal.smul_def,smul_eq_mul] at E
  refine E.trans ?_
  change 1.3 * (∫ s, f.val s ∂k.K) ≤ _
  have J := joint_price d k u.S (frontP u) (a := 1.28 * (0.105 * 5.284)) (c := 0)
    (fun t h ↦ by
      rw [add_zero]
      exact (le_abs_self _).trans (sigma_band d (frontP_off u) (fun x q ↦ (frontP_box d x q).2) h))
  rw [read_mean] at J
  change (∫ s, f.val s ∂k.K) ≤ _ at J
  linarith only [J,moment_nonneg k,law_pos d]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.frontP_box
#check @Reserve.tiltSlack_bounds
#print axioms Reserve.frontP_box
#print axioms Reserve.tiltSlack_bounds
