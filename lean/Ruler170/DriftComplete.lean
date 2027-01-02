module

public import Ruler170.DriftResult

/-! Completar la masa en el centro y retirar el átomo tras la localización. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Localization.Drift
open SparseRulers Ruler170.Windows Ruler170.Reduction Ruler170.Harmonic

open Ruler170.Bands (smaller corr_mono waste_mono)
open scoped ENNReal NNReal

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Sólo exigimos que el frente sea el mismo. Los cargos de los dos
intervalos de la derecha pueden disminuir al retirar masa. -/
theorem Seven.trim (p : Seven ν) (hf : Feasible μ) (hn : Feasible ν)
    (sub : μ ≤ ν) (same : front μ = front ν) : Seven μ := by
  have I : initial μ = initial ν := by rw [← front_mass,← front_mass,same]
  have C : Reduction.centre μ = Reduction.centre ν := by
    change (∫ x, x ∂front μ) / initial μ = (∫ x, x ∂front ν) / initial ν
    rw [same,I]
  have V : variance μ = variance ν := by
    change second μ (Reduction.centre μ) / initial μ =
      second ν (Reduction.centre ν) / initial ν
    rw [second,second,C,same,I]
  have P (x : ℝ) : probability μ x = probability ν x := by
    simp only [probability,Windows.count,same,I]
  have N (x : ℝ) : 0 ≤ probability ν x :=
    div_nonneg measureReal_nonneg measureReal_nonneg
  have E : extra μ ≤ extra ν := by
    simp only [extra,P]
    exact add_le_add (mul_le_mul_of_nonneg_left (smaller sub _) (N _))
      (mul_le_mul_of_nonneg_left (smaller sub _) (N _))
  have R (x : ℝ) (h : 0 < x) :
      (fold μ).real (Icc x 1) ≤ (fold ν).real (Icc x 1) := by
    rw [even hf h,even hn h]
    exact waste_mono sub x
  refine ⟨p.low.trans_eq I.symm,I.trans_le p.high,V.trans_le p.var,
    (add_le_add (smaller sub _) E).trans p.gap,
    (add_le_add (smaller sub _) E).trans p.total,?_,?_⟩
  · rw [I]
    exact (R _ (by norm_num)).trans p.early
  rw [I]
  exact (R _ (by norm_num)).trans p.late

/-- La medida mayor tiene la masa prescrita y un átomo estrictamente
positivo en el centro. No se toca la ley inicial. -/
theorem complete_mass {C : ℝ} (hf : Feasible μ) (lt : μ.real (Icc 0 1) < C) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ Feasible ν ∧ μ ≤ ν ∧
      front μ = front ν ∧ ν.real (Icc 0 1) = C ∧ 0 < ν {1/2} := by
  let w : ℝ≥0 := ⟨C - μ.real (Icc 0 1),sub_nonneg.mpr lt.le⟩
  let ν := μ + w • dirac (1/2 : ℝ)
  have sub : μ ≤ ν := Measure.le_add_right le_rfl
  have mid : (1/2 : ℝ) ∈ Icc 0 1 := by norm_num
  have skip : (1/2 : ℝ) ∉ Ico 0 (1/20) := by norm_num
  have mono := corr_mono sub
  rw [Dual.correlation_eq,Dual.correlation_eq] at mono
  refine ⟨ν,inferInstance,⟨?_,hf.2.trans mono⟩,sub,?_,?_,?_⟩
  · norm_num [ν,hf.1,Measure.dirac_apply' _ measurableSet_Icc.compl]
  · rw [front,front,show ν = μ + w • dirac (1/2 : ℝ) from rfl,restrict_add,
      restrict_smul,restrict_dirac,ite_eq_right skip,smul_zero,add_zero]
  · unfold ν
    rw [measureReal_add_apply,measureReal_nnreal_smul_apply,
      show (dirac (1/2 : ℝ)).real (Icc 0 1) = 1 by
        rw [measureReal_def,dirac_apply_of_mem mid,ENNReal.toReal_one],mul_one]
    change μ.real (Icc 0 1) + (C - μ.real (Icc 0 1)) = C
    ring
  have sub' : w • dirac (1/2 : ℝ) ≤ ν := Measure.le_add_left le_rfl
  refine lt_of_lt_of_le ?_ (sub' _)
  rw [smul_apply,dirac_apply_of_mem (mem_singleton _)]
  change (0 : ℝ≥0∞) < (w : ℝ≥0∞) * 1
  rw [mul_one,ENNReal.coe_pos]
  exact (show 0 < C - μ.real (Icc 0 1) from sub_pos.mpr lt)

end Ruler170.Localization.Drift
open Ruler170.Localization.Drift
#check @Seven.trim
#check @complete_mass
#print axioms Seven.trim
#print axioms complete_mass
