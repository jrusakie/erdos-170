module

public import Ruler170.ReserveProbability

/-! Positividad de la pendiente y anulación de la parte negativa en el semieje derecho. -/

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

theorem tilt_band (k : Tilt) {x : ℝ} (h : x ∈ Icc u.b 1) :
    let P := (mean k.K (prob u)).val x
    3.85625*P ≤ (mean k.K (lowWave u)).val x ∧
    -(5.26*1.3)*P ≤ (mean (reflectH k) (upWave u)).val x ∧
    (mean (reflectH k) (upWave u)).val x ≤ 0 := by
  dsimp only
  simp only [mean_apply]
  have l : ∀ s ∈ Icc (-0.11:ℝ) 0.11, x-s ∈ Icc (u.b-0.11) 1.11 :=
    fun s hs ↦ ⟨by linarith only [h.1,hs.2],by linarith only [h.2,hs.1]⟩
  refine ⟨?_,?_,?_⟩
  · rw [← integral_const_mul]
    apply integral_mono_ae ((mean_int _ (prob u) x).const_mul _) (mean_int _ _ _)
    filter_upwards [k.band] with s hs using (wave_band d (l s hs)).1
  · have m := integral_mono_measure (dominated k)
      (ae_of_all _ (fun z ↦ prob_nonneg u (x-z))) (mean_int k.K (prob u) x).smul_measure_nnreal
    rw [integral_smul_nnreal_measure, NNReal.smul_def,smul_eq_mul] at m
    rw [← neg_mul,mul_assoc]
    refine (mul_le_mul_of_nonpos_left m (by norm_num : (-5.26:ℝ) ≤ 0)).trans ?_
    rw [← integral_const_mul]
    apply integral_mono_ae ((mean_int _ (prob u) x).const_mul _) (mean_int _ _ _)
    filter_upwards [confined k] with s hs using (wave_band d (l s hs)).2.2.1
  apply integral_nonpos_of_ae
  filter_upwards [confined k] with s hs using (wave_band d (l s hs)).2.2.2

theorem slope_range (k : Tilt) (x : ℝ) (h : x ∈ Icc u.b 1) :
    0 ≤ (slope u k).val x ∧ (slope u k).val x ≤ (mean k.K (lowWave u)).val x := by
  rw [slope_at u k h]
  obtain ⟨l,m,r⟩ := tilt_band d k h
  have P : 0 ≤ (mean k.K (prob u)).val x := by
    rw [mean_apply]
    exact integral_nonneg fun _ ↦ prob_nonneg u _
  have W : 0 ≤ Borel.weight u.b x := by unfold Borel.weight; positivity
  refine ⟨?_,add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos W r)⟩
  rcases le_or_gt (x-u.b) 0.16 with a|a
  · have w : Borel.weight u.b x ≤ 0.105 := by
      unfold Borel.weight
      have q := (exp_le_exp.mpr (show 4*(x-u.b) ≤ 4*0.16 by linarith only [a])).trans
        Wide.br1600.up.2
      linarith only [q]
    linarith only [l,P,mul_le_mul_of_nonneg_left m W,mul_le_mul_of_nonneg_right w P]
  have p : (mean k.K (prob u)).val x = 0 := by
    rw [mean_apply]
    apply integral_eq_zero_of_ae
    filter_upwards [k.band] with s hs using prob_off d (by linarith only [a,hs.2])
  rw [p,mul_zero] at m l
  exact add_nonneg l (mul_nonneg W m)

theorem no_loss (k : Tilt) (h : 0 ≤ u.β) : negative (u.debt k) = 0 := by
  rw [split_debt,slope_eq u k d.even]
  exact ((fixed_pos d (extended d) (floor_ready d) k).plus
    ((Positive.density (fun x hx ↦ (slope_range d k x hx).1)).mul h)).loss

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.tilt_band
#check @Reserve.slope_range
#check @Reserve.no_loss
#print axioms Reserve.tilt_band
#print axioms Reserve.slope_range
#print axioms Reserve.no_loss
