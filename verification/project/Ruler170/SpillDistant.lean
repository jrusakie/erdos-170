module

public import Ruler170.SpillFloor

/-! El precio anterior del exceso basta desde tres décimas, aun sin las dos ventanas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes

theorem ratio_cap (t : ℝ) : (tier t).2 / (tier t).1 ≤ 0.00894 := by
  unfold tier
  split_ifs <;> norm_num

theorem distant_tier {t : ℝ} (h : 0.30 ≤ t) :
    2.59 ≤ (tier t).2 ∧ (0.35 ≤ t → 3.575 ≤ (tier t).2) := by
  unfold tier
  split_ifs <;> norm_num <;> linarith

theorem distant_budget {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)
    (k : Tilt) {t : ℝ} (ht : t ∈ Icc (0.30:ℝ) 1) :
    2.7868 ≤ 4*(tier t).2*floorAt u k t 0.00538 0 ∧
    (0.35 ≤ t → 3.5035 ≤ 4*(tier t).2*floorAt u k t 0.00538 0) := by
  obtain ⟨m,M⟩ := distant_tier ht.1
  obtain ⟨a,b⟩ := no_cut d k ht
  have E (l : 0.35 ≤ t) : 3.5035 ≤ 4*(tier t).2*floorAt u k t 0.00538 0 := by
    linarith only [mul_le_mul (M l) a (by norm_num) (by linarith only [m])]
  refine ⟨?_,E⟩
  rcases le_total t 0.35 with l|l
  · linarith only [mul_le_mul m (b l) (by norm_num) (by linarith only [m])]
  exact le_trans (by norm_num) (E l)

theorem ordinary {L : Signals} (h : Shares.Valid L) (t : ℝ)
    (v : Shares.excess.price chosen L ≤ Smoothed.fixedPrice) :
    ∃ x y, trial L x y (tier t).1 (tier t).2 ≤ 2.736624 := by
  obtain ⟨x,y,f⟩ := (price_iff Shares.excess (by norm_num [Shares.excess])
    (by norm_num [Shares.excess]) h _).mp v
  refine ⟨x,y,?_⟩
  have R : trial L x y (tier t).1 (tier t).2 ≤ 4*0.00894*feeTrial Shares.excess L x y := by
    rw [trial,feeTrial,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have e := mul_le_mul_of_nonneg_right (ratio_cap t)
      (show 0 ≤ (x i)^2 / 0.3 + (y i)^2 / 0.05 by positivity)
    dsimp only [Shares.excess]
    apply (add_le_add le_rfl e).trans_eq
    ring
  exact (R.trans (mul_le_mul_of_nonneg_left f (by norm_num))).trans
    (by norm_num [Smoothed.fixedPrice])

theorem distant {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)
    {k : Tilt} (p : Profiles k) {t : ℝ} (ht : t ∈ Icc (0.30:ℝ) 1)
    (v : Shares.excess.price chosen (contours p u.b (u.third t) (u.fourth t)) ≤
      Smoothed.fixedPrice) : Reduced u p t := by
  obtain ⟨x,y,c⟩ := ordinary (contour_valid p _ _ _) t v
  refine ⟨0,x,y,allowed (by intro z; exact le_rfl),?_⟩
  rw [curve,sub_zero]
  exact c.trans (le_trans (by norm_num) (distant_budget d k ht).1)

theorem checks {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)
    {k : Tilt} (p : Profiles k)
    (env : ∀ t ∈ Ioo (0:ℝ) u.b, Translation.Enclosure (fee u.V) t (u.gapValue k t))
    (low : ∀ t ∈ Ioo (0:ℝ) u.b,
      Shares.gap.price chosen (contours p u.b (u.first t) (u.second t)) ≤ Translation.price t)
    (near : ∀ t ∈ Ico u.b 0.30, Reduced u p t)
    (far : ∀ t ∈ Icc (0.30:ℝ) 1,
      Shares.excess.price chosen (contours p u.b (u.third t) (u.fourth t)) ≤
        Smoothed.fixedPrice) : Checks u p chosen := by
  refine ⟨env,low,fun t ht ↦ Reduced.point d ht ?_⟩
  rcases lt_or_ge t 0.30 with l|l
  · exact near t ⟨ht.1,l⟩
  exact distant d p ⟨l,ht.2⟩ (far t ⟨l,ht.2⟩)

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @distant_budget
#check @ordinary
#check @distant
#check @checks
#print axioms distant_budget
#print axioms ordinary
#print axioms distant
#print axioms checks
