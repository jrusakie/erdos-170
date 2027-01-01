module

public import Ruler170.ReservePairRead

/-! Envolventes aditivas antes de la propagación hacia el origen. -/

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


theorem price_bound {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.16) :
    |capPair t| ≤ 1 ∧ |minJoint t| ≤ 1 := by
  have H := pow_le_pow_left₀ ht.1 ht.2 2
  have E := pow_le_pow_left₀ ht.1 ht.2 4
  simp only [capPair,minJoint,abs_le]
  constructor <;> constructor <;> linarith only [H,E,sq_nonneg t,sq_nonneg (t^2)]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem pair_absolute {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.11) :
    (delta u (pair u)).val t ≤ capPair t + 1e-24 := by
  obtain ⟨w,Q⟩ := d.stationary
  have e : t ∈ Icc (0:ℝ) 0.16 := ⟨ht.1,by linarith only [ht.2]⟩
  have E := mul_le_mul Q.atom_close (price_bound e).1 (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at E
  have l : 0.6 ≤ u.a := by linarith only [(abs_le.mp Q.1.atom).1]
  apply le_of_mul_le_mul_left _ Q.1.atom_pos
  linarith only [l,abs_le.mp E,(abs_le.mp (pair_close d e)).2,DP.bill ht]

theorem joint_absolute {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.16) :
    minJoint t - 1e-24 ≤ (delta u (joint u)).val t := by
  obtain ⟨w,Q⟩ := d.stationary
  have E := mul_le_mul Q.atom_close (price_bound ht).2 (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at E
  have l : 0.6 ≤ u.a := by linarith only [(abs_le.mp Q.1.atom).1]
  apply le_of_mul_le_mul_left _ Q.1.atom_pos
  linarith only [l,abs_le.mp E,(abs_le.mp (joint_close d ht)).2,DJ.bill ht]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.pair_absolute
#check @Reserve.joint_absolute
#print axioms Reserve.pair_absolute
#print axioms Reserve.joint_absolute
