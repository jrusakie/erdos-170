module

public import Ruler170.GapTwoMeans

/-! Un desplazamiento y su opuesto sólo pueden cruzar el umbral en un sentido. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

open Stationary Stationary.Solution Enclose

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)
  {t x a c : ℝ} (ht : t ∈ Ioo (0.05:ℝ) u.b) (q : x ≤ t) (m : Provision (u.b-t) a c)

include d ht q m

theorem jump_positive {y : ℝ} (h : y ∈ Icc (0:ℝ) 0.16) :
    chargeAt u (x-y) (t-y) + chargeAt u (x+y) (t+y) ≤ 2*(a+c*y^2) := by
  rw [below_jump d (show x-y ≤ t-y by linarith only [q]) (by linarith only [ht.1,h.2])
    (by linarith only [ht.2,h.1]),zero_add]
  rcases lt_or_ge (t+y) u.b with l|l
  · rw [below_jump d (show x+y ≤ t+y by linarith only [q]) (by linarith only [ht.1,h.1]) l]
    have z := m.offset
    have j := m.slope
    positivity
  have E := above_jump d (show x+y ≤ t+y by linarith only [q]) l (by linarith only [ht.2,h.2])
  rw [show t+y-u.b = y-(u.b-t) by ring] at E
  exact E.trans (mul_le_mul_of_nonneg_left (m.cover y (by linarith only [l])) (by norm_num))

theorem jump_pair {y : ℝ} (h : y ∈ Icc (-0.16:ℝ) 0.16) :
    chargeAt u (x-y) (t-y) + chargeAt u (x+y) (t+y) ≤ 2*(a+c*y^2) := by
  rcases le_total 0 y with e|e
  · exact jump_positive d ht q m ⟨e,h.2⟩
  have g := jump_positive d ht q m
    (show -y ∈ Icc (0:ℝ) 0.16 from ⟨neg_nonneg.mpr e,by linarith only [h.1]⟩)
  rw [sub_neg_eq_add,sub_neg_eq_add,← sub_eq_add_neg,← sub_eq_add_neg,neg_sq,add_comm] at g
  exact g

theorem four_charges {z s : ℝ} (hz : z ∈ Ioo (-(1/20:ℝ)) (1/20))
    (hs : s ∈ Icc (-0.11:ℝ) 0.11) :
    chargeAt u (x-z-s) (t-z-s) + chargeAt u (x+z-s) (t+z-s) +
      (chargeAt u (x-z- -s) (t-z- -s) + chargeAt u (x+z- -s) (t+z- -s)) ≤
      2*(2*(a+c*(z^2+s^2))) := by
  have b := jump_pair d ht q m (show z+s ∈ Icc (-0.16:ℝ) 0.16 from
    ⟨by linarith only [hz.1,hs.1],by linarith only [hz.2,hs.2]⟩)
  have f := jump_pair d ht q m (show z-s ∈ Icc (-0.16:ℝ) 0.16 from
    ⟨by linarith only [hz.1,hs.2],by linarith only [hz.2,hs.1]⟩)
  simp only [sub_add_eq_sub_sub,← add_assoc] at b
  rw [show x-(z-s)=x-z+s by ring,show t-(z-s)=t-z+s by ring,
    ← add_sub_assoc,← add_sub_assoc] at f
  simp only [sub_neg_eq_add]
  linarith only [b,f]

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.jump_pair
#check @Gap.four_charges
#print axioms Gap.jump_pair
#print axioms Gap.four_charges
