module

public import Ruler170.ExtraPoint

/-! Costo para cada distancia con precio uniforme en los parámetros del competidor. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Extra

def cap (t : ℝ) := (tier t).2 + 0.00199 * (tier t).1

def lower (t β : ℝ) := 1.25*t - 0.1252 + 0.2*(β+0.004679)

theorem lower_le (t β : ℝ) : lower t β ≤ guarantee t β :=
  add_le_add le_rfl (le_max_left _ _)

theorem cap_pos {t : ℝ} (m : Margin t (tier t).1 (tier t).2) : 0 < cap t :=
  add_pos m.dpos (mul_pos (by norm_num) m.wpos)

theorem cap_le {t : ℝ} (m : Margin t (tier t).1 (tier t).2) :
    cap t + tariff t ≤ toll t * 0.012 := by
  unfold cap
  linarith only [m.budget,m.weight]

theorem rate_pos {t : ℝ} (m : Margin t (tier t).1 (tier t).2) : 0 < cap t/toll t :=
  div_pos (cap_pos m) (m.wpos.trans_le m.weight)

variable {u : Front} {k : Tilt} {p : Profiles k}

def Near (u : Front) (p : Profiles k) : Prop :=
  ∀ t ∈ Ico u.b 0.30, ∀ m : Margin t (tier t).1 (tier t).2,
    (rate (cap t/toll t) (rate_pos m)).price chosen (curve u p t (trim u t)) ≤
      toll t * lower t u.β

theorem Near.combine {x l r : ℝ} (h : x ∈ Icc (0:ℝ) 1) (e : u.β = (1-x)*l+x*r)
    (a : Near (atBeta u l) p) (b : Near (atBeta u r) p) : Near u p := by
  intro t ht m
  rw [blend_curve p e]
  have F := contour_valid p u.b ((atBeta u l).third t - trim (atBeta u l) t)
    ((atBeta u l).fourth t)
  have G := contour_valid p u.b ((atBeta u r).third t - trim (atBeta u r) t)
    ((atBeta u r).fourth t)
  have A := mul_le_mul_of_nonneg_left (a t ht m) (sub_nonneg.mpr h.2)
  have B := mul_le_mul_of_nonneg_left (b t ht m) h.1
  apply le_trans _ ((add_le_add A B).trans_eq ?_)
  · simp only [Share.price,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ blend_cost h (F i) (G i) _ _
  change (1-x)*(toll t*lower t l) + x*(toll t*lower t r) = toll t*lower t u.β
  rw [e]
  unfold lower
  ring

def Fixed (p : Profiles k) : Prop :=
  Edges fun a ↦ BaseBound (basis a) p ∧ Near (basis a) p

theorem fixed_prices {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)
    (h : Fixed p) (e : Edges fun a ↦ LawBound (atBeta u a) p) : Low u p ∧ Near u p := by
  obtain ⟨x,hx,r⟩ := split_beta d.limits
  simp only [Fixed,Edges,basis_eq d] at h
  exact ⟨Low.blend_of hx r (low_of_separate (atBeta u _) p h.1.1 e.1)
    (low_of_separate (atBeta u _) p h.2.1 e.2),Near.combine hx r h.1.2 h.2.2⟩

theorem all_prices {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)
    (ev : p.Even) (L : Light k) (v : Near u p) :
    ∀ t ∈ Icc u.b 1, Admissible u p chosen t := by
  intro t ht
  have m := tier_margin (t := t) ⟨(begin_bound d).1.trans ht.1,ht.2⟩
  have pos := m.wpos.trans_le m.weight
  rcases lt_or_ge t 0.30 with l|l
  · have a : t ∈ Icc u.b 0.30 := ⟨ht.1,l.le⟩
    refine ⟨0.00538,trim u t,_,rate_pos m,fixed_interaction d k ht,trim_allowed d a,?_,?_⟩
    · rw [mul_div_cancel₀ _ pos.ne']
      exact cap_le m
    exact (v t ⟨ht.1,l⟩ m).trans (mul_le_mul_of_nonneg_left
      ((lower_le _ _).trans (trimmed_floor d L a)) pos.le)
  exact reuse pos (Wide.point d p ev L ⟨l,ht.2⟩)

end Extra

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Extra.Near.combine
#check @Extra.fixed_prices
#check @Extra.all_prices
#print axioms Extra.Near.combine
#print axioms Extra.fixed_prices
#print axioms Extra.all_prices
