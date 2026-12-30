module

public import Ruler170.FilterCap
public import Ruler170.FilterSlab

/-! Extensión por cero del perfil, paridad y restricción exacta del solapamiento. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration

namespace Panel
variable (p : Panel)

def clip : ℝ → ℝ := (Icc (-1:ℝ) 1).indicator p.P
def single : Pair := fun i ↦ if i = 0 then p.clip else fun _ ↦ 0

theorem clip_eq {t : ℝ} (h : t ∈ Icc (-1:ℝ) 1) : p.clip t = p.P t :=
  indicator_of_mem h _

theorem clip_zero {t : ℝ} (h : t ∉ Icc (-1:ℝ) 1) : p.clip t = 0 :=
  indicator_of_notMem h _

theorem single_support (s : p.Sound) : ∀ i, Support 1 (p.single i) := by
  intro i
  by_cases q : i = 0
  · rw [single,ite_eq_left q]
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-1:ℝ) 1) p.P_cont.continuousOn
    refine ⟨⟨⟨p.P_cont.measurable.indicator measurableSet_Icc,|M|,fun t ↦ ?_⟩,
      (integrable_indicator_iff measurableSet_Icc).mpr p.P_cont.integrableOn_Icc⟩,
      fun t ↦ ?_,fun _ h ↦ p.clip_zero h⟩
    · by_cases h : t ∈ Icc (-1:ℝ) 1
      · rw [p.clip_eq h,← Real.norm_eq_abs]
        exact (hM _ h).trans (le_abs_self _)
      rw [p.clip_zero h,abs_zero]
      exact abs_nonneg _
    have E : -t ∈ Icc (-1:ℝ) 1 ↔ t ∈ Icc (-1:ℝ) 1 := by
      rw [mem_Icc,mem_Icc,← abs_le,← abs_le,abs_neg]
    by_cases h : t ∈ Icc (-1:ℝ) 1
    · rw [p.clip_eq (E.mpr h),p.clip_eq h,s.even]
    rw [p.clip_zero h,p.clip_zero (mt E.mp h)]
  rw [single,ite_eq_right q]
  exact ⟨⟨⟨measurable_const,0,fun _ ↦ (abs_zero).le⟩,integrable_zero _ _ _⟩,
    fun _ ↦ rfl,fun _ _ ↦ rfl⟩

theorem kernel_clip (a z : ℝ) (u : 0 ≤ z) (v : z ≤ 2) :
    kernel p.single a z = ∫ y in (-1:ℝ)..1-z, p.P y*(exp (a*(y+z))*p.P (y+z)) := by
  simp only [kernel,Fin.sum_univ_two,single,ite_true,show (1:Fin 2) ≠ 0 by decide,ite_false,
    Stationary.corr,tilted,zero_mul,integral_zero,add_zero]
  rw [intervalIntegral.integral_of_le (by linarith only [v]),← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : y ∈ Icc (-1:ℝ) (1-z)
  · rw [indicator_of_mem h,p.clip_eq ⟨h.1,by linarith only [h.2,u]⟩,
      p.clip_eq (show y+z ∈ Icc (-1:ℝ) 1 from
        ⟨by linarith only [h.1,u],by linarith only [h.2]⟩)]
  rw [indicator_of_notMem h]
  by_cases k : y ∈ Icc (-1:ℝ) 1
  · have j : y+z ∉ Icc (-1:ℝ) 1 := fun r ↦ h ⟨k.1,by linarith only [r.2]⟩
    rw [p.clip_zero j,mul_zero,mul_zero]
  rw [p.clip_zero k,zero_mul]

end Panel

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Panel.single_support
#check @Ruler170.FinitePoly.Panel.kernel_clip
#print axioms Ruler170.FinitePoly.Panel.single_support
#print axioms Ruler170.FinitePoly.Panel.kernel_clip
