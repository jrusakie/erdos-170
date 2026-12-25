import Ruler170.Leech

/-! # Mathematical controls for changes of the question -/
open Filter
open scoped Topology
namespace Ruler170.Controls
open Erdos170

/-- Admitting a mark one beyond n changes membership. -/
theorem shifted :
    ({1,2} : Finset ℕ) ∈ (Finset.range (1+2)).powerset.filter (PerfectRuler 1) ∧
    ({1,2} : Finset ℕ) ∉ PerfectRulersLengthN 1 := by decide +kernel

/-- Omitting the last distance changes coverage. -/
theorem missing_edge :
    (∀ k ∈ Finset.range 1, ∃ a₀ ∈ ({0} : Finset ℕ), ∃ a₁ ∈ ({0} : Finset ℕ),
      k = a₁ - a₀) ∧ ¬ PerfectRuler 1 {0} := by decide +kernel

theorem empty_zero :
    SparseRulers.IsRuler 0 ∅ ∧ (∅ : Finset ℕ) ∉ PerfectRulersLengthN 0 := by
  constructor
  · exact ⟨by simp, by intro d hd h; omega⟩
  · rw [zero_only]
    decide

/-- Every positive distance also costs a distinct reversed pair. -/
theorem count_pairs (n : ℕ) : 2*n ≤ F n ^ 2 := by
  classical
  obtain ⟨A,hA,hc⟩ := SparseRulers.Reference.minimizer n
  obtain ⟨f,_⟩ := Leech.ordered_pairs n hA
  rw [minimum_eq, ← hc]
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_coe, sq] using Fintype.card_le_of_injective f f.injective

theorem lower_sq : 2 ≤ erdos170.answer ^ 2 := by
  apply ge_of_tendsto erdos170.squared_limit
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply (le_div_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))).mpr
  exact_mod_cast count_pairs n

theorem square_changes_answer : erdos170.answer < erdos170.answer^2 := by
  nlinarith [lower_sq, sq_nonneg (erdos170.answer-1)]

theorem square_changes_target : ¬ Target (erdos170.answer^2) := by
  intro h
  exact square_changes_answer.ne (tendsto_nhds_unique erdos170 h)

def alternate (n : ℕ) : ℝ := if n%2 = 0 then 0 else 1

/-- A proof along the even subsequence cannot alone justify the conclusion. -/
theorem subsequence :
    Tendsto (fun n : ℕ => alternate (2*n)) atTop (𝓝 0) ∧
    ¬ Tendsto alternate atTop (𝓝 0) := by
  constructor
  · simp [alternate]
  · intro h
    have ht : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
      tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by dsimp; omega) tendsto_id
    have he : Tendsto (fun n : ℕ => alternate (2*n+1)) atTop (𝓝 1) := by
      have ha (n : ℕ) : alternate (2*n+1) = 1 := by unfold alternate; rw [if_neg (by omega)]
      simp_rw [ha]
      exact tendsto_const_nhds
    exact zero_ne_one (tendsto_nhds_unique (h.comp ht) he)

end Ruler170.Controls
