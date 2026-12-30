module

public import Ruler170.SpillStrip

/-! Pérdida del recorte controlada únicamente con el segundo momento de la ley par. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

def Light (k : Tilt) := (∫ z, z^2 ∂k.K) ≤ 0.00025

theorem square_int (k : Tilt) : Integrable (fun z : ℝ ↦ z^2) k.K := by
  refine (integrable_const (1:ℝ)).mono' (by fun_prop) ?_
  filter_upwards [k.band] with z hz
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  nlinarith only [hz.1,hz.2]

theorem even_pay {k : Tilt} (L : Light k) (f : Test)
    (h : ∀ z, f.val z + f.val (-z) ≤ 0.70*(9.2*z^2+0.000273)) :
    (∫ z, f.val z ∂k.K) ≤ 0.00091 := by
  have E := integral_map (μ := k.K) measurable_neg.aemeasurable
    (f := f.val) ((Borel.good f).meas.aestronglyMeasurable)
  rw [k.symm] at E
  have F : Integrable (fun z ↦ f.val (-z)) k.K :=
    ((Borel.good f).comp measurable_neg).integrable _
  have J := (square_int k).const_mul 9.2
  have N := integral_mono (((Borel.good f).integrable k.K).add F)
    ((J.add (integrable_const (0.000273:ℝ))).const_mul 0.70) h
  change (∫ z, f.val z + f.val (-z) ∂k.K) ≤ ∫ z, 0.70*(9.2*z^2+0.000273) ∂k.K at N
  rw [integral_add ((Borel.good f).integrable k.K) F,← E,integral_const_mul,
    integral_add J (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul] at N
  unfold Light at L
  linarith only [N,L]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem trim_budget {k : Tilt} (L : Light k) {t : ℝ} (ht : t ∈ Icc u.b 0.30) :
    read (mean k.K (trim u t)) u.ref ≤ 0.00091 := by
  rw [mean,read_right,← read_left,evaluate]
  exact even_pay L _ (trim_pair d ht)

def guarantee (t β : ℝ) :=
  1.25*t-0.1252 + max (0.2*(β+0.004679)) (2*(β+0.004679)-0.0079488)

theorem trimmed_floor {k : Tilt} (L : Light k) {t : ℝ} (ht : t ∈ Icc u.b 0.30) :
    guarantee t u.β ≤ floorAt u k t 0.00538 (trim u t) := by
  have E := local_floor d k (trim u t) ht
  have G := trim_budget d L ht
  have D : u.γ ≤ u.β + 0.004679 := by
    linarith only [d.shift,d.A.1,(atom_band d).2]
  rw [guarantee,← le_sub_iff_add_le',max_le_iff]
  constructor <;> linarith only [E,G,D,d.gap.2]

theorem trim_reduced {k : Tilt} (p : Profiles k) (L : Light k)
    {t : ℝ} (ht : t ∈ Icc u.b 0.30) (x y : Fin 2 → ℝ)
    (q : trial (curve u p t (trim u t)) x y (tier t).1 (tier t).2 ≤
      4*(tier t).2*guarantee t u.β) : Reduced u p t := by
  have m := tier_margin (t := t) ⟨(begin_bound d).1.trans ht.1,ht.2.trans (by norm_num)⟩
  exact ⟨_,x,y,trim_allowed d ht,q.trans (mul_le_mul_of_nonneg_left (trimmed_floor d L ht)
    (mul_nonneg (by norm_num) m.dpos.le))⟩

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @even_pay
#check @trim_budget
#check @trimmed_floor
#check @trim_reduced
#print axioms even_pay
#print axioms trim_budget
#print axioms trimmed_floor
#print axioms trim_reduced
