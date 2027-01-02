module

public import Ruler170.ReserveDescent

/-! Dos cotas sin error aditivo en todo el soporte de los desplazamientos. -/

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

theorem pair_quartic {t : ℝ} (ht : |t| ≤ 0.11) :
    (delta u (pair u)).val t ≤ 2.46376*t^2 - 2.7*t^4 := by
  have E := descend (fun s ↦ (delta u (pair u)).val s - capPair s)
    (r := 0.11) (by norm_num)
    (by rw [delta_zero]; norm_num [capPair])
    (fun s h ↦ by linarith only [pair_absolute d h])
    (by
      intro s h
      have j := abs_le.mp (pair_third d (t := s) ⟨h.1,by linarith only [h.2]⟩)
      dsimp only [capPair]
      linarith only [j.1,pow_nonneg h.1 3,show 0 ≤ s^4 by positivity])
    (t := |t|) ⟨abs_nonneg _,ht⟩
  have F : (delta u (pair u)).val |t| = (delta u (pair u)).val t := by
    rcases le_total 0 t with l|l
    · rw [abs_of_nonneg l]
    rw [abs_of_nonpos l,pair_even (extended d)]
  dsimp only [capPair] at E
  rw [F,sq_abs,show |t|^4 = t^4 by rw [← abs_pow,abs_of_nonneg (by positivity)]] at E
  linarith only [E]

theorem joint_quartic {t : ℝ} (ht : |t| ≤ 0.16) :
    1.07630*t^2 - 1.89*t^4 ≤ (delta u (joint u)).val t := by
  have E := descend (fun s ↦ minJoint s - (delta u (joint u)).val s)
    (r := 0.16) (by norm_num)
    (by rw [delta_zero]; norm_num [minJoint])
    (fun s h ↦ by linarith only [joint_absolute d h])
    (by
      intro s h
      have j := abs_le.mp (joint_third d (t := s) ⟨h.1,by linarith only [h.2]⟩)
      dsimp only [minJoint]
      linarith only [j.2,pow_nonneg h.1 3,
        mul_le_mul_of_nonneg_right h.2 (pow_nonneg h.1 3)])
    (t := |t|) ⟨abs_nonneg _,ht⟩
  have F : (delta u (joint u)).val |t| = (delta u (joint u)).val t := by
    rcases le_total 0 t with l|l
    · rw [abs_of_nonneg l]
    rw [abs_of_nonpos l,joint_even (extended d)]
  dsimp only [minJoint] at E
  rw [F,sq_abs,show |t|^4 = t^4 by rw [← abs_pow,abs_of_nonneg (by positivity)]] at E
  linarith only [E]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.pair_quartic
#check @Reserve.joint_quartic
#print axioms Reserve.pair_quartic
#print axioms Reserve.joint_quartic
