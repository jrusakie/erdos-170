module

public import Ruler170.SpillMoment

/-! Dos límites cuadráticos para la potencia restante con coeficientes fijos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

def allowance (t : ℝ) :=
  if t < 0.2102 then 0.15+4*(t-0.16019)+30*(t-0.16019)^2
  else 0.26+5*(t-0.2102)+40*(t-0.2102)^2

theorem single_tier {t w d l r a b c e : ℝ} (h : t ∈ Icc l r)
    (p : 0 ≤ c)
    (u : a+b*(l-e)+c*(l-e)^2 + d/w*5.18675 ≤ 4*d*(1.25*l-0.1252))
    (v : a+b*(r-e)+c*(r-e)^2 + d/w*5.18675 ≤ 4*d*(1.25*r-0.1252)) :
    a+b*(t-e)+c*(t-e)^2 + d/w*5.18675 ≤ 4*d*(1.25*t-0.1252) := by
  rcases h.1.eq_or_lt with f|f
  · exact f ▸ u
  have E := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr h.2)
  have F := mul_le_mul_of_nonneg_left v (sub_nonneg.mpr h.1)
  have G := mul_nonneg (mul_nonneg (mul_nonneg p (sub_nonneg.mpr h.1)) (sub_nonneg.mpr h.2))
    (sub_nonneg.mpr (h.1.trans h.2))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (f.trans_le h.2))
  linarith only [E,F,G]

set_option maxHeartbeats 800000 in
theorem fit_tiers {t : ℝ} (h : t ∈ Ico (0.16019:ℝ) 0.30) :
    allowance t + (tier t).2/(tier t).1*5.18675 ≤ 4*(tier t).2*(1.25*t-0.1252) := by
  have l₀ := h.1
  unfold tier
  split
  · rename_i hi
    rw [allowance,ite_eq_left (by linarith only [hi] : t < 0.2102)]
    exact single_tier (w := 133.54) (d := 0.61) (l := 0.16019) (r := 0.165) (a := 0.15) (b := 4) (c := 30) (e := 0.16019)
      ⟨l₀,hi.le⟩ (by norm_num) (by norm_num) (by norm_num)
  rename_i h₀
  have l₁ : 0.165 ≤ t := le_of_not_gt h₀
  split
  · rename_i hi
    rw [allowance,ite_eq_left (by linarith only [hi] : t < 0.2102)]
    exact single_tier (w := 141.29) (d := 0.695) (l := 0.165) (r := 0.17) (a := 0.15) (b := 4) (c := 30) (e := 0.16019)
      ⟨l₁,hi.le⟩ (by norm_num) (by norm_num) (by norm_num)
  rename_i h₁
  have l₂ : 0.17 ≤ t := le_of_not_gt h₁
  split
  · rename_i hi
    rw [allowance,ite_eq_left (by linarith only [hi] : t < 0.2102)]
    exact single_tier (w := 149.56) (d := 0.784) (l := 0.17) (r := 0.18) (a := 0.15) (b := 4) (c := 30) (e := 0.16019)
      ⟨l₂,hi.le⟩ (by norm_num) (by norm_num) (by norm_num)
  rename_i h₂
  have l₃ : 0.18 ≤ t := le_of_not_gt h₂
  split
  · rename_i hi
    rw [allowance,ite_eq_left (by linarith only [hi] : t < 0.2102)]
    exact single_tier (w := 166.66) (d := 0.97) (l := 0.18) (r := 0.20) (a := 0.15) (b := 4) (c := 30) (e := 0.16019)
      ⟨l₃,hi.le⟩ (by norm_num) (by norm_num) (by norm_num)
  rename_i h₃
  have l₄ : 0.20 ≤ t := le_of_not_gt h₃
  split
  · rename_i hi
    rw [allowance,ite_eq_left (by linarith only [hi] : t < 0.2102)]
    exact single_tier (w := 203.06) (d := 1.36) (l := 0.20) (r := 0.2102) (a := 0.15) (b := 4) (c := 30) (e := 0.16019)
      ⟨l₄,hi.le⟩ (by norm_num) (by norm_num) (by norm_num)
  rename_i h₄
  have l₅ : 0.2102 ≤ t := le_of_not_gt h₄
  split
  · rename_i hi
    rw [allowance,ite_eq_right h₄]
    exact single_tier (w := 222.6) (d := 0.569) (l := 0.2102) (r := 0.22) (a := 0.26) (b := 5) (c := 40) (e := 0.2102)
      ⟨l₅,hi.le⟩ (by norm_num) (by norm_num) (by norm_num)
  rename_i h₅
  have l₆ : 0.22 ≤ t := le_of_not_gt h₅
  split
  · rename_i hi
    rw [allowance,ite_eq_right h₄]
    exact single_tier (w := 242.1) (d := 0.774) (l := 0.22) (r := 0.25) (a := 0.26) (b := 5) (c := 40) (e := 0.2102)
      ⟨l₆,hi.le⟩ (by norm_num) (by norm_num) (by norm_num)
  rename_i h₆
  have l₇ : 0.25 ≤ t := le_of_not_gt h₆
  split
  · rename_i hi
    rw [allowance,ite_eq_right h₄]
    exact single_tier (w := 304.9) (d := 1.428) (l := 0.25) (r := 0.30) (a := 0.26) (b := 5) (c := 40) (e := 0.2102)
      ⟨l₇,hi.le⟩ (by norm_num) (by norm_num) (by norm_num)
  rename_i h₇
  have l₈ : 0.30 ≤ t := le_of_not_gt h₇
  exact (h.2.not_ge l₈).elim

theorem fits_beta {t β : ℝ} (h : t ∈ Ico (0.16019:ℝ) 0.30) (p : -0.004679 ≤ β) :
    allowance t + (tier t).2/(tier t).1*5.18675 ≤ 4*(tier t).2*guarantee t β := by
  have M := tier_margin (t := t) ⟨h.1,h.2.le.trans (by norm_num)⟩
  apply (fit_tiers h).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) M.dpos.le)
  exact le_add_of_nonneg_right (le_max_of_le_left (by linarith only [p]))

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @single_tier
#check @fit_tiers
#check @fits_beta
#print axioms single_tier
#print axioms fit_tiers
#print axioms fits_beta
