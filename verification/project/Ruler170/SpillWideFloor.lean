module

public import Ruler170.SpillWideLine

/-! Presupuesto tras el recorte, con prolongación de la adjunta más allá de uno. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Wide

open Enclose Exact.Short Stationary Stationary.Solution

variable {A : Axes} {Z : Test} {u : Front} (d : Domain (exactSource A Z) u)

include d

theorem late_pair {t : ℝ} (ht : t ∈ Icc (0.51:ℝ) 1) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 0.11) :
    1.52832 - 108.125*z^2 ≤ u.W.val (t-z) + u.W.val (t+z) := by
  have H := late d (x := t-z) ⟨by linarith only [ht.1,hz.2],by linarith only [ht.2,hz.1]⟩
  rcases le_total (t+z) 1 with q|q
  · have K := late d (x := t+z) ⟨by linarith only [ht.1,hz.1],q⟩
    linarith only [K,H,sq_nonneg z]
  have K := tail d (x := t+z) ⟨q,by linarith only [ht.2,hz.2]⟩
  linarith only [K,H,ht.2,sq_nonneg (z-0.016)]

theorem end_mean {k : Tilt} (L : Light k) {t : ℝ} (ht : t ∈ Icc (0.51:ℝ) 1) :
    0.75 ≤ (u.U k).val t := by
  have G := average_cap L ((-1:ℝ) • mirrorAt t u.W) (a := 108.125) (c := -1.52832)
    (by norm_num) (by
      intro z hz
      rw [scale_val,scale_val,mirrorAt_apply,mirrorAt_apply,sub_neg_eq_add]
      rcases le_total 0 z with p|p
      · linarith only [late_pair d ht (z := z) ⟨p,hz.2⟩]
      have e := late_pair d ht (z := -z) ⟨neg_nonneg.mpr p,by linarith only [hz.1]⟩
      rw [sub_neg_eq_add,← sub_eq_add_neg] at e
      linarith only [e])
  simp only [scale_val,mirrorAt_apply,integral_const_mul] at G
  rw [Front.U,mean_apply]
  linarith only [G]

theorem budget (k : Tilt) {t m : ℝ} (ht : t ∈ Icc (0.30:ℝ) 1) (hm : 0 ≤ m)
    (q : m ≤ (u.U k).val t) : 0.621922*m - 0.0652 ≤ floorAt u k t 0.00538 0 := by
  have L : 0.621922 ≤ u.a+u.β := by linarith only [d.shift,d.gap.1,d.A.1]
  have J := mul_le_mul L q hm ((by norm_num : (0:ℝ) ≤ 0.621922).trans L)
  have a : mean k.K 0 = 0 := (Borel.slice (lift k.K)).map_zero
  have v := mul_le_mul_of_nonneg_left (mixed_upper d k (M := 5.4) ht (Or.inr rfl)) d.gap.1
  rw [floorAt,a,show read 0 u.ref = 0 from u.ref.val.map_zero]
  obtain ⟨w,S⟩ := d.stationary
  have ha : |u.a| ≤ 0.627 := by
    rw [abs_of_pos S.1.atom_pos]
    linarith only [(Enclose.verified_residuals.narrow.toTables.narrow S).2.1]
  have e := mul_le_mul (mul_le_mul ha (beta_cap d) (abs_nonneg _) (by norm_num)) (Z_abs d k t)
    (abs_nonneg _) (by norm_num)
  rw [← abs_mul,← abs_mul] at e
  rw [after_eq (extended d) k (by linarith only [ht.1,(begin_bound d).2]) ht.2]
  linarith only [J,(abs_le.mp e).2,(abs_le.mp (quadratic_loss d k t)).1,v,d.gap.2]

theorem middle_floor (k : Tilt) {t : ℝ} (ht : t ∈ Icc (0.35:ℝ) 0.51) :
    0.3029 ≤ floorAt u k t 0.00538 0 :=
  (by norm_num : (0.3029:ℝ) ≤ 0.621922*0.592 - 0.0652).trans
    (budget d k ⟨le_trans (by norm_num) ht.1,ht.2.trans (by norm_num)⟩
      (by norm_num) (middle d k ht))

theorem end_floor {k : Tilt} (L : Light k) {t : ℝ} (ht : t ∈ Icc (0.51:ℝ) 1) :
    0.4012 ≤ floorAt u k t 0.00538 0 :=
  (by norm_num : (0.4012:ℝ) ≤ 0.621922*0.75 - 0.0652).trans
    (budget d k ⟨le_trans (by norm_num) ht.1,ht.2⟩ (by norm_num) (end_mean d L ht))

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.end_mean
#check @Wide.budget
#check @Wide.middle_floor
#check @Wide.end_floor
#print axioms Wide.end_mean
#print axioms Wide.budget
#print axioms Wide.middle_floor
#print axioms Wide.end_floor
