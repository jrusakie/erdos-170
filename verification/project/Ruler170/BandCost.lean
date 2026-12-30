module

public import Ruler170.BandRepair

/-!
# An oriented competitor and its fully admissible extension

The extension only serves to choose the correct leaf. The estimate
charges the atom and the missing length on the original band.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
open scoped ENNReal NNReal
noncomputable section

namespace Ruler170.Bands
open Reduction Windows Ruler170.Dual SparseRulers

variable {r : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem unchanged (ν : Measure ℝ) (hr : 1/20 ≤ r) (b : ℝ≥0) :
    front ν = front (ν + b • endStrip r) := by
  have E : Ico (0:ℝ) (1/20) ∩ Icc r 1 = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr fun _ h ↦ (h.1.2.trans_le hr).not_ge h.2.1
  rw [front,front,endStrip,restrict_add,restrict_smul,restrict_restrict measurableSet_Ico,
    E,restrict_empty,smul_zero,add_zero]

theorem cover_price (a b : ℝ≥0) (h : r ≤ 1) :
    (a • dirac (0:ℝ) + b • endStrip r).real univ = (a:ℝ)+b*(1-r) := by
  rw [measureReal_add_apply,measureReal_nnreal_smul_apply,measureReal_nnreal_smul_apply,
    endStrip,measureReal_restrict_apply_univ,Real.volume_real_Icc_of_le h]
  simp

theorem Guard.extend (h : Guard μ r) (price : 1-r ≤ 2e-20) (hr : r < 1)
    (low : μ.real (Icc 0 1) ≤ 1.56101782110330) :
    ∃ ξ ν : Measure ℝ, IsFiniteMeasure ξ ∧ IsFiniteMeasure ν ∧
      Guard ξ r ∧ Feasible ν ∧ ξ ≤ ν ∧ front ξ = front ν ∧
      initial (Reduction.reflect ν) ≤ initial ν + 0.01 ∧
      (ν.real (Icc 0 1))^2 ≤ 2.43677664 ∧
      ξ.real (Icc 0 1) ≤ μ.real (Icc 0 1) + 3000000000*(1-r) := by
  obtain ⟨ρ,i,g,M,Q⟩ := orient h
  let a : ℝ≥0 := ⟨3000000000*(1-r),mul_nonneg (by norm_num) (sub_nonneg.mpr hr.le)⟩
  let b := a⁻¹
  let ξ := ρ + a • dirac (0:ℝ)
  let ν := ξ + b • endStrip r
  let T := a • dirac (0:ℝ) + b • endStrip r
  have A : (a:ℝ) = 3000000000*(1-r) := rfl
  have H : 0 < (a:ℝ) := by rw [A]; exact mul_pos (by norm_num) (sub_pos.mpr hr)
  have p : a*b = 1 := mul_inv_cancel₀ (by exact_mod_cast H.ne')
  have cost : T.real univ ≤ 4e-10 := by
    have B : (b:ℝ)*(1-r) = 1/3000000000 := by
      change (a:ℝ)⁻¹ * (1-r) = _
      rw [A]
      have d := sub_pos.mpr hr
      field_simp
    unfold T
    rw [cover_price a b h.hi,B,A]
    linarith
  have add (S : Set ℝ) : ν.real S ≤ ρ.real S + 4e-10 := by
    have E : ν = ρ+T := add_assoc _ _ _
    rw [E,measureReal_add_apply]
    exact add_le_add_right ((measureReal_mono (subset_univ _)).trans cost) _
  have sub : ξ ≤ ν := Measure.le_add_right le_rfl
  have f : ρ ≤ ν := (show ρ ≤ ξ from Measure.le_add_right le_rfl).trans sub
  refine ⟨ξ,ν,inferInstance,inferInstance,g.keep a,g.finish a b p,sub,
    unchanged ξ (by linarith) b,?_,?_,?_⟩
  · have L := add (Ioc (19/20) 1)
    rw [← last_mass,← last_mass] at L
    have D : initial ρ ≤ initial ν := smaller f _
    linarith only [L,Q,D]
  · have U : ν.real (Icc 0 1) ≤ 1.56101782110330 + 4e-10 :=
      (add _).trans (add_le_add_left (M.trans_le low) _)
    exact (pow_le_pow_left₀ measureReal_nonneg U 2).trans (by norm_num)
  · unfold ξ
    rw [measureReal_add_apply,M,measureReal_nnreal_smul_apply,A]
    simp

end Ruler170.Bands

#print axioms Ruler170.Bands.Guard.extend
