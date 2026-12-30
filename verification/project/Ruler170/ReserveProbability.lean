module

public import Ruler170.ReserveLines

/-! Control de los saltos por la ley del frente, sin hipótesis de densidad. -/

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



theorem prob_nonneg (u : Front) (x : ℝ) : 0 ≤ (prob u).val x := by
  rw [prob,mean_apply]
  refine integral_nonneg fun z ↦ ?_
  rw [stepBelow_eq]
  split <;> norm_num

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem prob_off {x : ℝ} (h : u.b+0.05 ≤ x) : (prob u).val x = 0 := by
  rw [prob,mean_apply]
  apply integral_eq_zero_of_ae
  filter_upwards [d.support] with z hz
  rw [stepBelow_eq,ite_eq_right (not_lt.mpr (by linarith only [h,hz.2]))]
  rfl

theorem prob_half {x : ℝ} (h : x < u.b) : 0.5 ≤ (prob u).val x := by
  let f := stepBelow u.b
  have E := integral_map (μ := u.law) measurable_neg.aemeasurable
    ((good f).meas.comp (measurable_const.sub measurable_id) :
      Measurable fun z ↦ f.val (x-z)).aestronglyMeasurable
  rw [d.even] at E
  change (∫ z, f.val (x-z) ∂u.law) = ∫ z, f.val (x- -z) ∂u.law at E
  have I : Integrable (fun z ↦ f.val (x- -z)) u.law :=
    ((good f).comp (measurable_const.sub measurable_neg)).integrable _
  have M : (∫ _ : ℝ, (1:ℝ) ∂u.law) ≤ ∫ z, f.val (x-z) + f.val (x- -z) ∂u.law := by
    refine integral_mono (integrable_const _) ((mean_int _ f x).add I) (fun z ↦ ?_)
    dsimp only [f]
    rw [stepBelow_eq,stepBelow_eq]
    split_ifs <;> norm_num
    linarith
  rw [integral_const,d.mass,one_smul,integral_add (mean_int _ f x) I] at M
  rw [prob,mean_apply]
  change 0.5 ≤ ∫ z, f.val (x-z) ∂u.law
  linarith only [M,E]

theorem wave_band {x : ℝ} (h : x ∈ Icc (u.b-0.11) 1.11) :
    let P := (prob u).val x
    3.85625*P ≤ (lowWave u).val x ∧
    (lowWave u).val x ≤ 3.856257*P + 9.1573*max (u.b-x) 0 ∧
    -5.26*P ≤ (upWave u).val x ∧ (upWave u).val x ≤ 0 := by
  dsimp only
  rw [low_val d (extended d) h,up_val d h]
  obtain ⟨⟨a,b⟩,⟨c,e⟩⟩ := jump_size d
  have p := prob_nonneg u x
  have A := mul_le_mul_of_nonneg_right a p
  have B := mul_le_mul_of_nonneg_right b p
  have C := mul_le_mul_of_nonneg_right c p
  have E := mul_le_mul_of_nonneg_right e p
  by_cases y : x < u.b
  · have m := prob_half d y
    obtain ⟨s,t⟩ := drift_size d (x := x)
      ⟨by linarith only [(begin_bound d).1,h.1],y.le⟩
    rw [ite_eq_left y,ite_eq_left y,max_eq_left (sub_nonneg.mpr y.le)]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [A,B,C,E,m,y,s,t,h.1]
  rw [ite_eq_right y,ite_eq_right y,max_eq_right (sub_nonpos.mpr (le_of_not_gt y))]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [p,A,B,C,E]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.prob_half
#check @Reserve.wave_band
#print axioms Reserve.prob_half
#print axioms Reserve.wave_band
