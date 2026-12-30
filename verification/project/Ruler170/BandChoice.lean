module

public import Ruler170.Trim
public import Ruler170.InnerBand

/-!
# Choosing the heavier end before making the asymmetric repair

The autocorrelation is invariant under reflection. After localization,
the product of the two end masses is at most the length of the last
tenth plus the surplus there. This fixes the orientation even after a
very small filling measure has been added at the lighter end.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Bands
open Reduction Windows Ruler170.Dual Ruler170.Localization SparseRulers

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {r a b : ℝ}

theorem reflected (μ : Measure ℝ) [IsFiniteMeasure μ] :
    correlation (reflect μ) = correlation μ := by
  have f : Measurable (fun x : ℝ ↦ 1-x) := by fun_prop
  have g : Measurable (fun z : ℝ × ℝ ↦ z.2-z.1) := by fun_prop
  have E : (fun z : ℝ × ℝ ↦ z.2-z.1) ∘
      Prod.map (fun x : ℝ ↦ 1-x) (fun x : ℝ ↦ 1-x) =
      (fun z : ℝ × ℝ ↦ z.2-z.1) ∘ Prod.swap := by
    funext z
    simp only [Function.comp_apply,Prod.map_fst,Prod.map_snd,Prod.fst_swap,Prod.snd_swap]
    ring
  rw [correlation,reflect,map_prod_map μ μ f f,map_map g (by fun_prop),E,
    ← map_map g measurable_swap,prod_swap]
  rfl

theorem Guard.reflect (h : Guard μ r) : Guard (Reduction.reflect μ) r := by
  refine ⟨?_,h.lo,h.hi,by rw [reflected]; exact h.covers⟩
  rw [Reduction.reflect,map_apply (by fun_prop) measurableSet_Icc.compl]
  apply measure_mono_null _ h.support
  intro x hx a
  exact hx ⟨by linarith [a.2],by linarith [a.1]⟩

theorem orient (h : Guard μ r) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ Guard ν r ∧
      ν.real (Icc 0 1) = μ.real (Icc 0 1) ∧ initial (reflect ν) ≤ initial ν := by
  rcases le_total (initial (reflect μ)) (initial μ) with l|l
  · exact ⟨μ,inferInstance,h,rfl,l⟩
  exact ⟨reflect μ,inferInstance,h.reflect,mass_reflect μ,by rwa [involution]⟩

omit [IsFiniteMeasure μ] in
theorem last_mass (μ : Measure ℝ) :
    initial (reflect μ) = μ.real (Ioc (19/20) 1) := by
  have E : (fun x : ℝ ↦ 1-x) ⁻¹' Ico 0 (1/20) = Ioc (19/20) 1 := by
    ext x
    simp only [mem_preimage,mem_Ico,mem_Ioc]
    constructor <;> rintro ⟨l,u⟩ <;> constructor <;> linarith
  rw [initial,reflect,measureReal_def,map_apply (by fun_prop) measurableSet_Ico,E,measureReal_def]

theorem far (h : Feasible μ) (d : Data a b μ) :
    initial (reflect μ) < 0.2 := by
  have A : initial μ * initial (reflect μ) ≤ (correlation μ).real (Icc 0.9 1) := by
    rw [last_mass,initial,← measureReal_prod_prod,correlation,measureReal_def,measureReal_def,
      map_apply (by fun_prop) measurableSet_Icc]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro z hz
    obtain ⟨⟨l,u⟩,⟨e,f⟩⟩ := hz
    exact ⟨by linarith,by linarith⟩
  have sub : Icc (0.9:ℝ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc (by norm_num) le_rfl
  rw [← Ruler170.Dual.balance h,measureReal_add_apply,
    measureReal_restrict_apply measurableSet_Icc,inter_eq_left.mpr sub,
    Real.volume_real_Icc_of_le (by norm_num)] at A
  have E : (slack μ).real (Icc 0.9 1) ≤ (slack μ).real (Icc 0.40 1) :=
    measureReal_mono (Icc_subset_Icc (by norm_num) le_rfl)
  have F := d.s40
  unfold waste at F
  by_contra! p
  linarith only [A,E,F,mul_le_mul d.low p (by norm_num) (le_trans (by norm_num) d.low)]

theorem chosen (h : Feasible ν) (frontier : initial (reflect ν) ≤ initial ν + 0.01)
    (d : Data a b ν ∨ Data a b (reflect ν)) : Data a b ν := by
  rcases d with d|d
  · exact d
  have H := far (reflect_feasible h) d
  rw [involution] at H
  linarith only [d.low,H,frontier]

end Ruler170.Bands

#print axioms Ruler170.Bands.chosen
#print axioms Ruler170.Bands.orient
