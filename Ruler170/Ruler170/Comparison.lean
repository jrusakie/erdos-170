import Ruler170.Answer
import Ruler170.Refine
import Ruler170.Witness

/-!
# Squared costs and unrestricted difference bases
The strict upper bound contradicts a lower bound of 2.4421 for the free
problem as well. This whole file is independent of the value construction
in the sense that it is not imported by the answer.
-/
open scoped Topology
open Filter

namespace Ruler170.Example

theorem upper : SparseRulers.Reference.rulerConstant ≤ 10001341 / 6400000 := by
  apply (Refinement.profile_bound vzero (by decide : 0 < 256)
    (by decide : 0 < target) (A := atom) valid).trans
  rw [Refinement.mass, total, target, atom]
  have hs : Real.sqrt ((256:ℝ) * 2560000000000) = 25600000 := by
    rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  push_cast
  rw [hs]
  norm_num

end Ruler170.Example

namespace Erdos170

theorem erdos170.squared_upper :
    erdos170.answer^2 ≤ 100026821798281 / 40960000000000 := by
  rw [erdos170.answer, Ruler170.value_eq]
  have h := SparseRulers.Reference.one_le_rulerConstant
  exact (pow_le_pow_left₀ (by linarith) Ruler170.Example.upper 2).trans_eq (by norm_num)

theorem erdos170.squared_lt : erdos170.answer^2 < 24421 / 10000 :=
  erdos170.squared_upper.trans_lt (by norm_num)

theorem erdos170.squared_limit :
    Tendsto (fun n => (F n : ℝ)^2 / n) atTop (𝓝 (erdos170.answer^2)) := by
  simpa only [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)] using erdos170.pow 2

theorem erdos170.eventual :
    ∀ᶠ n in atTop, (F n : ℝ)^2 / n < 24421 / 10000 :=
  erdos170.squared_limit.eventually (gt_mem_nhds erdos170.squared_lt)

end Erdos170

namespace Ruler170.Unrestricted
open Erdos170

/-- All positive distances through n, no constraint on the integer marks. -/
def sizes (n : ℕ) : Set ℕ :=
  {s | ∃ A : Finset ℤ, A.card = s ∧
    ∀ d : ℕ, 1 ≤ d → d ≤ n → ∃ x ∈ A, x+(d:ℤ) ∈ A}

noncomputable def D (n : ℕ) : ℕ := sInf (sizes n)

theorem restricted_witness (n : ℕ) : F n ∈ sizes n := by
  obtain ⟨A,hA,hc⟩ := SparseRulers.Reference.minimizer n
  let f : ℕ ↪ ℤ := ⟨Nat.cast, Nat.cast_injective⟩
  refine ⟨A.map f, ?_, ?_⟩
  · rw [Finset.card_map, minimum_eq, hc]
  · intro d hd hn
    obtain ⟨x,hx,hy⟩ := hA.2 d hd hn
    exact ⟨f x, Finset.mem_map.mpr ⟨x,hx,rfl⟩, Finset.mem_map.mpr
      ⟨x+d,hy, (Nat.cast_add x d : ((x+d:ℕ):ℤ) = (x:ℤ)+d)⟩⟩

theorem attained (n : ℕ) : D n ∈ sizes n :=
  Nat.sInf_mem ⟨_,restricted_witness n⟩

theorem dominates (n : ℕ) : D n ≤ F n := Nat.sInf_le (restricted_witness n)

theorem squared_cost_le (n : ℕ) : (D n : ℝ)^2/n ≤ (F n : ℝ)^2/n :=
  div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast dominates n) 2)
    (Nat.cast_nonneg _)

theorem eventual : ∀ᶠ n in atTop, (D n : ℝ)^2/n < 24421 / 10000 :=
  erdos170.eventual.mono fun n h => (squared_cost_le n).trans_lt h

theorem upper_of_limit {x : ℝ} (h : Tendsto (fun n => (D n : ℝ)^2/n) atTop (𝓝 x)) :
    x ≤ 100026821798281 / 40960000000000 :=
  (le_of_tendsto_of_tendsto h erdos170.squared_limit
    (Eventually.of_forall squared_cost_le)).trans erdos170.squared_upper

theorem exclusion : ¬ ∃ x : ℝ, 24421 / 10000 ≤ x ∧
    Tendsto (fun n => (D n : ℝ)^2/n) atTop (𝓝 x) := by
  rintro ⟨x,hx,h⟩
  exact (not_le_of_gt (by norm_num : (100026821798281:ℝ) / 40960000000000 < 24421 / 10000))
    (hx.trans (upper_of_limit h))

end Ruler170.Unrestricted

#print axioms Ruler170.Refinement.profile_bound
#print axioms Ruler170.Example.valid
#print axioms Erdos170.erdos170.squared_upper
#print axioms Erdos170.erdos170.eventual
#print axioms Ruler170.Unrestricted.exclusion
