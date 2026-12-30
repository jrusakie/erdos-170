module

public import Ruler170.SpillJetRight

/-! Promedio de una sola recta de apoyo, sin suponer regularidad de la ley. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem atom_band : 0.626600 ≤ u.a ∧ u.a ≤ 0.626601 := by
  obtain ⟨w,S⟩ := d.stationary
  have E := abs_le.mp S.atom_close
  unfold Stationary.a₀ at E
  constructor <;> linarith only [E.1,E.2]

theorem raw_first {x : ℝ} (h : x ∈ Icc u.b 0.27) :
    1.25*x-0.118 + 2*(u.β+0.004679) ≤ (raw u).val x := by
  obtain ⟨m,n,q⟩ := near_boxes d h
  obtain ⟨a,g⟩ := atom_band d
  have X := (begin_bound d).1.trans h.1
  have W : 0 ≤ u.W.val x := by linarith only [m,X]
  have J : 0 ≤ u.a := by linarith only [a]
  have U : 2 ≤ u.W.val x - u.a*u.Y.val x := by
    linarith only [W,a,mul_le_mul_of_nonneg_left q J]
  have B := mul_le_mul_of_nonneg_left U (by linarith only [d.limits.1] : 0 ≤ u.β+0.004679)
  have E := mul_le_mul_of_nonneg_left n J
  have R := mul_le_mul_of_nonneg_right a W
  rw [raw_right (extended d) ⟨h.1,h.2.trans (by norm_num)⟩]
  linarith only [B,E,R,m,X,g]

theorem raw_middle {x : ℝ} (h : x ∈ Icc (0.27:ℝ) 0.41) :
    1.25*x-0.118 + 2*(u.β+0.004679) ≤ (raw u).val x := by
  obtain ⟨a,g⟩ := atom_band d
  have W := W_narrow d (x := x)
    ⟨le_trans (by norm_num) h.1,h.2.trans (by norm_num)⟩
  have E := mul_le_mul_of_nonneg_right (show 0.621922 ≤ u.a+u.β by
    linarith only [d.shift,d.gap.1,d.A.1]) (by linarith only [W,h.1] : 0 ≤ u.W.val x)
  have R := mul_le_mul (mul_le_mul (show |u.a| ≤ 0.627 by rw [abs_le]; constructor <;>
      linarith only [a,g]) (beta_cap d) (abs_nonneg _) (by norm_num))
    (middle_abs d h) (abs_nonneg _) (by norm_num)
  rw [← abs_mul,← abs_mul] at R
  rw [raw_right (extended d) ⟨by linarith only [h.1,(begin_bound d).2],h.2.trans (by norm_num)⟩]
  linarith only [W,E,h.1,(abs_le.mp R).2,d.limits.2]

theorem raw_lever {x : ℝ} (h : x ∈ Icc (0.05:ℝ) 0.41) :
    1.25*x-0.118 + 2*(u.β+0.004679) ≤ (raw u).val x := by
  rcases lt_or_ge x u.b with l|l
  · exact raw_left d ⟨h.1,l⟩
  rcases le_total x 0.27 with j|j
  · exact raw_first d ⟨l,j⟩
  exact raw_middle d ⟨j,h.2⟩

theorem local_after (k : Tilt) {t : ℝ} (ht : t ∈ Icc u.b 0.30) :
    1.25*t-0.11891 + 2*(u.β+0.004679) ≤ u.after k t := by
  have G : 1.25*t-0.118 + 2*(u.β+0.004679) ≤ (mean k.K (raw u)).val t := by
    apply pair_lower
    intro z hz
    have H := (begin_bound d).1
    have p := raw_lever d (x := t-z) ⟨by linarith only [H,hz.2,ht.1],by linarith only [hz.1,ht.2]⟩
    have q := raw_lever d (x := t+z) ⟨by linarith only [H,hz.1,ht.1],by linarith only [hz.2,ht.2]⟩
    linarith only [p,q]
  rw [after_raw]
  linarith only [G,(abs_le.mp (quadratic_loss d k t)).1]

theorem local_mixed (k : Tilt) {t : ℝ} (ht : t ∈ Icc u.b 0.30) :
    ceiling (u.loss k) (Ioo (t-u.b) t) + ceiling (u.U k) (Ioo (t-u.b) t) ≤ 1.8 := by
  rw [show (1.8:ℝ) = 0.45+1.35 by norm_num]
  apply add_le_add (least (by norm_num) ?_) (least (by norm_num) ?_)
  · intro x hx
    have E := loss_cap d k (t := x) (by linarith only [hx.2,ht.2])
      ((exp_le_exp.mpr (by linarith only [hx.2,ht.2,(begin_bound d).1])).trans exp_middle)
    linarith only [E]
  intro x hx
  exact U_cap d k (by linarith only [ht.1,hx.1]) (by linarith only [hx.2,ht.2])

theorem local_floor (k : Tilt) (c : Test) {t : ℝ} (ht : t ∈ Icc u.b 0.30) :
    1.25*t-0.12429 + 2*(u.β+0.004679) - 1.8*u.γ - read (mean k.K c) u.ref ≤
      floorAt u k t 0.00538 c := by
  rw [floorAt]
  linarith only [local_after d k ht,mul_le_mul_of_nonneg_left (local_mixed d k ht) d.gap.1]

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @raw_lever
#check @local_after
#check @local_floor
#print axioms raw_lever
#print axioms local_after
#print axioms local_floor
