module

public import Ruler170.ReserveCenter

/-! Dos funciones pares determinan el término principal, también para leyes atómicas. -/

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

def pulse (u : Front) (s : ℝ) :=
  (∫ x in (1:ℝ)..1+s, u.W.val x) - ∫ x in (1-s)..1, u.W.val x

theorem pulse_formula {u : Front} (e : Extended u) (s : ℝ) :
    (delta u Borel.interval).val s = pulse u s := by
  have I (a b : ℝ) : IntervalIntegrable u.W.val volume a b :=
    ⟨(Borel.good _).integrable _,(Borel.good _).integrable _⟩
  have T : (∫ x in (-1-s)..(-1:ℝ), u.W.val x) = ∫ x in (1:ℝ)..1+s, u.W.val x := by
    have q := intervalIntegral.integral_comp_neg (a := 1) (b := 1+s) u.W.val

    simp only [e.even,show -(1+s) = -1-s by ring] at q
    exact q.symm
  rw [delta_at,Borel.interval,Borel.evaluate,Borel.evaluate,integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  change (∫ x in (-1:ℝ)..1, u.W.val (x-s)) - (∫ x in (-1:ℝ)..1, u.W.val x) = _
  rw [intervalIntegral.integral_comp_sub_right u.W.val,
    ← intervalIntegral.integral_add_adjacent_intervals (I _ (-1)) (I _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (I (-1) (1-s)) (I _ 1),T,pulse]
  ring

theorem joint_formula {u : Front} (e : Extended u) (s : ℝ) :
    (delta u (joint u)).val s = (delta u (pair u)).val s + pulse u s / 2 := by
  rw [← pulse_formula e,delta_at,delta_at,delta_at,joint,Affine.add,Affine.add,
    Affine.scale,Affine.scale]
  ring

theorem pair_even {u : Front} (e : Extended u) (s : ℝ) :
    (delta u (pair u)).val (-s) = (delta u (pair u)).val s :=
  delta_even e (Borel.mirror _ _) s

theorem joint_even {u : Front} (e : Extended u) (s : ℝ) :
    (delta u (joint u)).val (-s) = (delta u (joint u)).val s := by
  apply delta_even e _ s
  have L : flip Borel.interval = Borel.interval :=
    (reverse_lift (Bands.seg 1)).trans (lift_eq (Bands.flip_seg 1))
  rw [joint,pair,flip.map_add,flip.map_smul,Borel.mirror,L]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem pair_formula {s : ℝ} (h : s ∈ Icc (0:ℝ) 0.16) :
    (delta u (pair u)).val s = u.a*(fixedD 0 0 - fixedD 0 (-s)) := by
  have q := double_zero (extended d) (t := 0) ⟨by norm_num,le_rfl⟩
  rw [shift_zero] at q
  rw [← pair_even (extended d),delta_at,double_zero (extended d)
    ⟨by linarith only [h.2],neg_nonpos.mpr h.1⟩,q,D0 d,← left_read,← left_read,shift_zero]
  ring

omit d in
theorem average_delta (μ : Measure ℝ) [IsFiniteMeasure μ] (a : μ.real univ = 1)
    (r : X) (f : Test) :
    read (mean μ f) r - read u.W r =
      ∫ s, (Borel.slice r f).val s - read u.W r ∂μ := by
  rw [read_mean,integral_sub ((Borel.good _).integrable _) (integrable_const _),
    integral_const,a,one_smul]

theorem main_formula (k : Tilt) :
    mainPart u k = (∫ s, ∫ z, (delta u (joint u)).val (z+s) ∂u.law ∂k.K)
      - (∫ s, (delta u (pair u)).val s ∂k.K)/2 := by
  have E := averaged u k d
  rw [doubleMean,Front.U,Means.exchange,← initial_cancellation d] at E
  have L := average_delta (u := u) k.K probReal_univ (joint u) (mean u.law u.W)
  have R := average_delta (u := u) k.K probReal_univ (pair u) u.W
  have J : (fun s ↦ (Borel.slice (joint u) (mean u.law u.W)).val s - read u.W (joint u)) =
      fun s ↦ ∫ z, (delta u (joint u)).val (z+s) ∂u.law := by
    funext s
    have i : Integrable (fun z ↦ (Borel.slice (joint u) u.W).val (z+s)) u.law :=
      ((Borel.good _).comp (measurable_id.add measurable_const)).integrable _
    simp only [slice_mean,delta,sub_val,fixed_val,integral_sub i (integrable_const _),
      integral_const,d.mass,one_smul]
  rw [J] at L
  rw [← L]
  change _ = _ - (∫ s, (Borel.slice (pair u) u.W).val s - read u.W (pair u) ∂k.K)/2
  rw [← R,E]
  ring

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.pulse_formula
#check @Reserve.joint_formula
#check @Reserve.pair_formula
#check @Reserve.main_formula
#print axioms Reserve.pulse_formula
#print axioms Reserve.joint_formula
#print axioms Reserve.pair_formula
#print axioms Reserve.main_formula
