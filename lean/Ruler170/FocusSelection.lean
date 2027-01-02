module

public import Ruler170.JetResult

/-! Selección y evaluación sin usar ninguna fórmula del problema discreto. -/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Exact.Short
open Stationary

theorem selected : Value answer := by
  rw [Enclose.verified_residuals.answer_eq]
  exact Enclose.verified_residuals.narrow.toTables.select.1

theorem value_iff (c : ℝ) : Value c ↔ c = answer :=
  ⟨fun H ↦ Enclose.verified_residuals.narrow.toTables.arc.value_unique.unique H selected,
    fun h ↦ h.symm ▸ selected⟩

theorem solution_mass {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w) :
    mass a h = answer :=
  (value_iff _).mp ⟨a,b,h,w,S,rfl⟩

theorem integral_value {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w) :
    answer = a + ∫ t in Icc b 1, h t := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact (solution_mass S).symm
  exact S.1.off

theorem answer_pos : 0 < answer := by
  obtain ⟨a,b,h,w,S,H⟩ := selected
  rw [H]
  exact Reduction.mass_pos S.1.profile

theorem square_cut : answer^2 < 2.43677664 := by
  rw [Enclose.verified_residuals.answer_eq]
  have hi := (abs_lt.mp Enclose.verified_residuals.narrow.toTables.arc.enclosure.2.2.2).2
  unfold printedSq at hi
  linarith only [hi]

theorem value_error (n : ℕ) : |(value n:ℝ) - answer| < (1/2:ℝ)^n := by
  rw [Enclose.verified_residuals.answer_eq]
  exact Enclose.verified_residuals.accuracy n

/-- The series is absolutely convergent. Its truncation has a uniform error
bound even at a rounding tie. No information about the discrete optimum is used. -/
theorem expansion_certificate :
    (∀ n, -1 ≤ bit n ∧ bit n ≤ 1) ∧
    HasSum (fun n ↦ (term n:ℝ)) (answer - 2) ∧
    Summable (fun n ↦ |(term n:ℝ)|) ∧
    ∀ n : ℕ, |2 + ∑ i ∈ Finset.range n, (term i:ℝ) - answer| <
      (2147483649 / 4294967296) / 2^n := by
  have R := Enclose.verified_residuals
  have C := R.narrow
  rw [R.answer_eq]
  simp_rw [R.bit_eq,R.term_eq]
  exact ⟨C.ternary,C.series,C.series.summable.abs,fun n ↦ by rw [C.digits]; exact C.error n⟩

end Ruler170.Exact.Short
open Ruler170.Exact.Short
#check @value_iff
#check @solution_mass
#print axioms selected
#print axioms solution_mass
#print axioms integral_value
#print axioms answer_pos
#print axioms square_cut
#print axioms value_error
#print axioms Ruler170.Exact.Short.expansion_certificate
