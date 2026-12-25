module

public import Profiles.Classification
import all AllSpans

/-!
# A second route to convergence of the official minimum

This proof uses the profile equivalence and the finite tiling estimate.
It does not invoke the original convergence or cost-transfer theorem.
-/
@[expose] public section
open Filter MeasureTheory SparseRulers
open scoped Topology
namespace Erdos170

private theorem floor_from_tile {n : ℕ} (hn : 0 < n) :
    ∃ x ∈ Reference.feasibleMasses, x ≤ ((F n:ℝ)+2) / Real.sqrt n := by
  obtain ⟨A,hA,hf⟩ := Reference.minimizer n
  obtain ⟨μ,hm,h,hb⟩ := Reference.measure_of_ruler hn hA
  refine ⟨_,⟨μ,hm,h,rfl⟩,hb.trans ?_⟩
  rw [hf,minimum_eq]
  gcongr
  norm_num

theorem via_profiles :
    Tendsto (fun n ↦ (F n:ℝ)/Real.sqrt n) atTop (𝓝 (sInf Reference.feasibleMasses)) := by
  have hne : Reference.feasibleMasses.Nonempty := by
    obtain ⟨x,hx,_⟩ := floor_from_tile (n:=1) one_pos
    exact ⟨x,hx⟩
  have hb : BddBelow Reference.feasibleMasses := by
    refine ⟨0,fun x hx ↦ ?_⟩
    obtain ⟨μ,_,_,rfl⟩ := hx
    exact measureReal_nonneg
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hr := (Reference.sqrt_grows.const_div_atTop 2).eventually_lt_const (sub_pos.mpr ha)
    filter_upwards [hr,eventually_gt_atTop 0] with n hh hn
    obtain ⟨x,hx,h⟩ := floor_from_tile hn
    rw [add_div] at h
    linarith only [h,csInf_le hb hx,hh]
  · intro a ha
    obtain ⟨_,⟨μ,hm,hμ,rfl⟩,hl⟩ := exists_lt_of_csInf_lt hne ha
    let ν : FiniteMeasure ℝ := ⟨μ,hm⟩
    obtain ⟨A,hA,hw⟩ := (profiles ν).mp hμ
    have he : (ν.mass:ℝ) = μ.real (Set.Icc 0 1) := by
      rw [measureReal_def,measure_of_measure_compl_eq_zero hμ.1]
      rfl
    filter_upwards [(mass_limit hw).eventually_lt_const (he.trans_lt hl),eventually_gt_atTop 0]
      with n h hn
    apply lt_of_le_of_lt _ h
    rw [minimum_eq]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Reference.F_le_card hn ((membership _ _).mp (hA n)).1))
      (Real.sqrt_nonneg _)
end Erdos170
#print axioms Erdos170.via_profiles
