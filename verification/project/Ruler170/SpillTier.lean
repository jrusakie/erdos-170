module

public import Ruler170.SpillMargins

/-! Once intervalos cubren todo el soporte y fijan las dos constantes racionales. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open Harmonic (freq)

def tier (t : ℝ) : ℝ × ℝ :=
  if t < 0.165 then (133.54,0.61) else
  if t < 0.17 then (141.29,0.695) else
  if t < 0.18 then (149.56,0.784) else
  if t < 0.20 then (166.66,0.97) else
  if t < 0.2102 then (203.06,1.36) else
  if t < 0.22 then (222.6,0.569) else
  if t < 0.25 then (242.1,0.774) else
  if t < 0.30 then (304.9,1.428) else
  if t < 0.35 then (417.9,2.59) else
  if t < 0.4 then (535.7,3.78) else
  (655,3.575)

set_option maxHeartbeats 800000 in
theorem tier_margin {t : ℝ} (ht : t ∈ Icc (0.16019:ℝ) 1) :
    Margin t (tier t).1 (tier t).2 := by
  obtain ⟨l₀,h⟩ := ht
  unfold tier
  split
  · rename_i hi
    have f : 133.54 ≤ toll t := middle_weight (y := 0.35213) (by norm_num) (by norm_num)
      (by norm_num [freq]) (by norm_num) (by norm_num) l₀ h
    have d : exp (-2*t) ≤ 0.726 := upper_direct (by norm_num) l₀ (by norm_num) (by norm_num)
    have r : overlap t ≤ 0 := by rw [overlap,ite_eq_left (by linarith only [hi])]
    refine ⟨by norm_num,by norm_num,f,?_⟩
    change 0.61 + (exp (-2*t) + overlap t) ≤ _
    linarith only [d,r,f]
  rename_i h₀
  have l₁ : 0.165 ≤ t := le_of_not_gt h₀
  split
  · rename_i hi
    have f : 141.29 ≤ toll t := middle_weight (y := 0.36221) (by norm_num) (by norm_num)
      (by norm_num [freq]) (by norm_num) (by norm_num) l₁ h
    have d : exp (-2*t) ≤ 0.719 := upper_direct (by norm_num) l₁ (by norm_num) (by norm_num)
    have r : overlap t ≤ 0 := by rw [overlap,ite_eq_left (by linarith only [hi])]
    refine ⟨by norm_num,by norm_num,f,?_⟩
    change 0.695 + (exp (-2*t) + overlap t) ≤ _
    linarith only [d,r,f]
  rename_i h₁
  have l₂ : 0.17 ≤ t := le_of_not_gt h₁
  split
  · rename_i hi
    have f : 149.56 ≤ toll t := middle_weight (y := 0.37265) (by norm_num) (by norm_num)
      (by norm_num [freq]) (by norm_num) (by norm_num) l₂ h
    have d : exp (-2*t) ≤ 0.712 := upper_direct (by norm_num) l₂ (by norm_num) (by norm_num)
    have r : overlap t ≤ 0 := by rw [overlap,ite_eq_left (by linarith only [hi])]
    refine ⟨by norm_num,by norm_num,f,?_⟩
    change 0.784 + (exp (-2*t) + overlap t) ≤ _
    linarith only [d,r,f]
  rename_i h₂
  have l₃ : 0.18 ≤ t := le_of_not_gt h₂
  split
  · rename_i hi
    have f : 166.66 ≤ toll t := middle_weight (y := 0.39338) (by norm_num) (by norm_num)
      (by norm_num [freq]) (by norm_num) (by norm_num) l₃ h
    have d : exp (-2*t) ≤ 0.698 := upper_direct (by norm_num) l₃ (by norm_num) (by norm_num)
    have r : overlap t ≤ 0 := by rw [overlap,ite_eq_left (by linarith only [hi])]
    refine ⟨by norm_num,by norm_num,f,?_⟩
    change 0.97 + (exp (-2*t) + overlap t) ≤ _
    linarith only [d,r,f]
  rename_i h₃
  have l₄ : 0.20 ≤ t := le_of_not_gt h₃
  split
  · rename_i hi
    have f : 203.06 ≤ toll t := middle_weight (y := 0.43422) (by norm_num) (by norm_num)
      (by norm_num [freq]) (by norm_num) (by norm_num) l₄ h
    have d : exp (-2*t) ≤ 0.671 := upper_direct (by norm_num) l₄ (by norm_num) (by norm_num)
    have r : overlap t ≤ 0 := by rw [overlap,ite_eq_left (by linarith only [hi])]
    refine ⟨by norm_num,by norm_num,f,?_⟩
    change 1.36 + (exp (-2*t) + overlap t) ≤ _
    linarith only [d,r,f]
  rename_i h₄
  have l₅ : 0.2102 ≤ t := le_of_not_gt h₄
  split
  · rename_i hi
    exact at_jump l₅ hi.le
  rename_i h₅
  have l₆ : 0.22 ≤ t := le_of_not_gt h₅
  split
  · rename_i hi
    have f : 242.1 ≤ toll t := middle_weight (y := 0.47414) (by norm_num) (by norm_num)
      (by norm_num [freq]) (by norm_num) (by norm_num) l₆ h
    have d : exp (-2*t) ≤ 0.645 := upper_direct (by norm_num) l₆ (by norm_num) (by norm_num)
    have r : overlap t ≤ 1.004 := upper_reflect hi.le (by norm_num) (by norm_num) (by norm_num)
    refine ⟨by norm_num,by norm_num,f,?_⟩
    change 0.774 + (exp (-2*t) + overlap t) ≤ _
    linarith only [d,r,f]
  rename_i h₆
  have l₇ : 0.25 ≤ t := le_of_not_gt h₆
  split
  · rename_i hi
    have f : 304.9 ≤ toll t := middle_weight (y := 0.53214) (by norm_num) (by norm_num)
      (by norm_num [freq]) (by norm_num) (by norm_num) l₇ h
    have d : exp (-2*t) ≤ 0.607 := upper_direct (by norm_num) l₇ (by norm_num) (by norm_num)
    have r : overlap t ≤ 1.017 := upper_reflect hi.le (by norm_num) (by norm_num) (by norm_num)
    refine ⟨by norm_num,by norm_num,f,?_⟩
    change 1.428 + (exp (-2*t) + overlap t) ≤ _
    linarith only [d,r,f]
  rename_i h₇
  have l₈ : 0.30 ≤ t := le_of_not_gt h₇
  split
  · rename_i hi
    have f : 417.9 ≤ toll t := middle_weight (y := 0.62297) (by norm_num) (by norm_num)
      (by norm_num [freq]) (by norm_num) (by norm_num) l₈ h
    have d : exp (-2*t) ≤ 0.549 := upper_direct (by norm_num) l₈ (by norm_num) (by norm_num)
    have r : overlap t ≤ 1.042 := upper_reflect hi.le (by norm_num) (by norm_num) (by norm_num)
    refine ⟨by norm_num,by norm_num,f,?_⟩
    change 2.59 + (exp (-2*t) + overlap t) ≤ _
    linarith only [d,r,f]
  rename_i h₈
  have l₉ : 0.35 ≤ t := le_of_not_gt h₈
  split
  · rename_i hi
    have f : 535.7 ≤ toll t := middle_weight (y := 0.70530) (by norm_num) (by norm_num)
      (by norm_num [freq]) (by norm_num) (by norm_num) l₉ h
    have d : exp (-2*t) ≤ 0.497 := upper_direct (by norm_num) l₉ (by norm_num) (by norm_num)
    have r : overlap t ≤ 1.082 := upper_reflect hi.le (by norm_num) (by norm_num) (by norm_num)
    refine ⟨by norm_num,by norm_num,f,?_⟩
    change 3.78 + (exp (-2*t) + overlap t) ≤ _
    linarith only [d,r,f]
  rename_i h₉
  have last : 0.4 ≤ t := le_of_not_gt h₉
  exact far_margin last h

theorem tier_positive (t : ℝ) : 0.569 ≤ (tier t).2 := by
  unfold tier
  split_ifs <;> norm_num

theorem reserve {t : ℝ} (h : t ∈ Icc (0.16019:ℝ) 1) :
    0.569 ≤ toll t * 0.01001 - tariff t := by
  exact (tier_positive t).trans (le_sub_iff_add_le.mpr (tier_margin h).budget)

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @tier_margin
#check @reserve
#print axioms tier_margin
#print axioms reserve
