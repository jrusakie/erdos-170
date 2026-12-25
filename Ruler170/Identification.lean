import Ruler170.Statement
import RulerMinimum

/-! # The finite minima agree, even at zero -/
namespace Erdos170
open SparseRulers

theorem coverage_eq : PerfectRuler = Reference.PerfectRuler := rfl

theorem domain_eq (N : ℕ) : PerfectRulersLengthN N = Reference.rulers N := by
  ext A
  simp only [PerfectRulersLengthN, Reference.rulers, Finset.mem_filter, coverage_eq]

theorem membership (N : ℕ) (A : Finset ℕ) :
    A ∈ PerfectRulersLengthN N ↔ IsRuler N A ∧ A.Nonempty := by
  rw [domain_eq, Reference.mem_rulers_iff]

private theorem eq_min {S T : Finset ℕ} (h : S = T) (hs : S.Nonempty) (ht : T.Nonempty) :
    S.min' hs = T.min' ht := by
  subst T
  rfl

theorem minimum_eq (N : ℕ) : F N = Reference.F N :=
  eq_min (congrArg (Finset.image Finset.card) (domain_eq N)) _ _

theorem zero_only (A : Finset ℕ) : A ∈ PerfectRulersLengthN 0 ↔ A = {0} := by
  rw [domain_eq, Reference.mem_rulers_zero]

theorem at_zero : F 0 = 1 := by
  unfold F
  rw [Finset.min'_eq_iff]
  constructor
  · exact Finset.mem_image.mpr ⟨{0}, (zero_only _).mpr rfl, Finset.card_singleton _⟩
  · intro n hn
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hn
    simp [(zero_only _).mp hA]

theorem endpoints {N : ℕ} {A : Finset ℕ} (h : A ∈ PerfectRulersLengthN N) :
    0 ∈ A ∧ N ∈ A := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [(zero_only _).mp h]
  have hr := ((membership ..).mp h).1
  obtain ⟨x,hx,hy⟩ := hr.2 N hN le_rfl
  have := hr.1 _ hy
  have hz : x = 0 := by omega
  subst x
  exact ⟨hx,by simpa using hy⟩

theorem target_eq (x : ℝ) :
    Target x ↔ Filter.Tendsto (fun N : ℕ => (Reference.F N : ℝ) / Real.sqrt N)
      Filter.atTop (nhds x) := by
  simp only [Target, minimum_eq]

end Erdos170
