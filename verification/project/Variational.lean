module

public import AllSpans
public import Histogram

@[expose] public section

/-! # Identifying the all-span ruler constant with the infimum over feasible measures -/

namespace SparseRulers

open Finset MeasureTheory

theorem Histogram.multiplicity_neg {ι : Type*} [Fintype ι] (site : ι → ℕ) (d : ℤ) :
    multiplicity site (-d) = multiplicity site d := by
  classical
  unfold multiplicity
  refine card_bij' (fun p _ ↦ p.swap) (fun p _ ↦ p.swap) ?_ ?_ (by simp) (by simp)
  · rintro ⟨i,j⟩ hij
    simp only [mem_filter,mem_univ,true_and,Prod.swap] at hij ⊢
    omega
  · rintro ⟨i,j⟩ hij
    simp only [mem_filter,mem_univ,true_and,Prod.swap] at hij ⊢
    omega

namespace Reference

/-- Every positive-span restricted ruler supplies an actual feasible measure. -/
theorem measure_of_ruler {N : ℕ} (hN : 0 < N) {A : Finset ℕ} (hA : IsRuler N A) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ Feasible μ ∧
      μ.real (Set.Icc 0 1) ≤ (A.card+2)/Real.sqrt ((N:ℝ)+1) := by
  classical
  let site (a : A) := a.val
  have hp (d : ℕ) (hd : d ≤ N) : 1 ≤ Histogram.multiplicity site (d:ℤ) := by
    have ex : ∃ a ∈ A, a+d ∈ A := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · obtain ⟨a,ha,_⟩ := hA.2 N hN le_rfl
        exact ⟨a,ha,by simpa⟩
      · exact hA.2 d hpos hd
    obtain ⟨a,ha,hb⟩ := ex
    apply card_pos.mpr
    exact ⟨(⟨a+d,hb⟩,⟨a,ha⟩),mem_filter.mpr ⟨mem_univ _, by simp [site]⟩⟩
  have signed (d : ℤ) (h₁ : -(N:ℤ) ≤ d) (h₂ : d ≤ N) : 1 ≤ Histogram.multiplicity site d := by
    cases d with
    | ofNat d => exact hp d (Int.ofNat_le.mp h₂)
    | negSucc d =>
      change 1 ≤ Histogram.multiplicity site (-((d+1:ℕ):ℤ))
      rw [Histogram.multiplicity_neg]
      exact hp _ (by omega)
  obtain ⟨μ,hm,hf,hc⟩ := Histogram.grid_measure (m := N+1) (by omega) (by omega)
    (by decide : 0 < 1) site (fun i ↦ Nat.lt_succ_of_le (hA.1 _ i.property)) signed
  refine ⟨μ,hm,hf,hc.trans_eq ?_⟩
  have hR : 0 < (N:ℝ)+1 := by positivity
  simp only [Fintype.card_coe,Nat.cast_add,Nat.cast_one,mul_one]
  rw [show (1:ℝ)-N/(N+1) = 1/(N+1) by field_simp; ring,
    Real.sqrt_div (by norm_num), Real.sqrt_one]
  ring

/-- Feasible masses approach the all-span limit from above. -/
theorem exists_nearby_feasible {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ Feasible μ ∧ μ.real (Set.Icc 0 1) < rulerConstant+ε := by
  let f (n : ℕ) := ((F (n+1):ℝ)+7)/Real.sqrt ((n+1:ℕ):ℝ)
  have hs : sInf (Set.range f) < rulerConstant+ε := lt_add_of_pos_right _ hε
  obtain ⟨_,⟨n,rfl⟩,hn⟩ := exists_lt_of_csInf_lt (Set.range_nonempty f) hs
  obtain ⟨A,hA,hF⟩ := minimizer (n+1)
  obtain ⟨μ,hm,hf,hc⟩ := measure_of_ruler (Nat.succ_pos n) hA
  refine ⟨μ,hm,hf,(hc.trans ?_).trans_lt hn⟩
  dsimp only [f]
  rw [hF]
  gcongr <;> norm_num

/-- The full feasible class, including singular measures and endpoint atoms. -/
def feasibleMasses : Set ℝ := {x | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ Feasible μ ∧
  μ.real (Set.Icc 0 1) = x}

theorem rulerConstant_eq_inf : rulerConstant = sInf feasibleMasses := by
  obtain ⟨μ,hm,hf,_⟩ := exists_nearby_feasible (show (0:ℝ)<1 by norm_num)
  have nonempty : feasibleMasses.Nonempty := ⟨_,μ,hm,hf,rfl⟩
  have lower : ∀ x ∈ feasibleMasses, rulerConstant ≤ x := by
    rintro _ ⟨ν,hn,hv,rfl⟩
    exact rulerConstant_le_mass ν hv
  refine le_antisymm (le_csInf nonempty lower) ?_
  by_contra! hh
  obtain ⟨ν,hn,hv,hr⟩ := exists_nearby_feasible (sub_pos.mpr hh)
  have hx := csInf_le (show BddBelow feasibleMasses from ⟨_,lower⟩)
    (show ν.real (Set.Icc 0 1) ∈ feasibleMasses from ⟨ν,hn,hv,rfl⟩)
  linarith only [hx,hr]

end Reference
end SparseRulers

#print axioms SparseRulers.Reference.rulerConstant_eq_inf
