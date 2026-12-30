module

public import Ruler170.FocusEquality
public import Ruler170.RapidQueries

/-!
# Exact identification, rigidity, and certified evaluation

The total rational evaluator has no proposal as an input. An independent
reader may accelerate it. A rejected proposal has no effect on the identity
of the limit. A second algorithm constructs a certified tape of integers
directly from the number of bits.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Ruler170.Exact.Short

/-- Try the small rational verifier, with the proved series evaluator as fallback. -/
def withFallback (n : ℕ) (s : String) : ℚ :=
  match Portable.Codec.evaluate n s with
  | some y => y
  | none => value n

theorem withFallback_error (n : ℕ) (s : String) :
    |(withFallback n s:ℝ) - answer| < (1/2:ℝ)^n := by
  rw [withFallback]
  cases e : Portable.Codec.evaluate n s with
  | none => exact value_error _
  | some y =>
    have H := (Portable.Codec.returned e).2
    change |(y:ℝ) - answer| < _
    rwa [Rat.cast_def]

end Ruler170.Exact.Short

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.Stationary Ruler170.Reduction

/-- A direct description by the unique solution in the stated window. -/
theorem erdos170.integral_limit :
    ∃ a b h w, Solution a b h w ∧
      (∀ a' b' h' w', Solution a' b' h' w' → a' = a ∧ b' = b ∧ h' = h ∧ w' = w) ∧
      Tendsto (fun N => F N / √N) atTop (𝓝 (a + ∫ t in Icc b 1, h t)) := by
  obtain ⟨a,b,h,w,S,_⟩ := erdos170.restricted_profile
  refine ⟨a,b,h,w,S,fun _ _ _ _ T ↦
    Enclose.verified_residuals.narrow.toTables.arc.unique T S,?_⟩
  rw [← Short.integral_value S]
  exact erdos170.restricted_limit

/-- The error of the returned numerator and denominator relative to the actual limit. -/
theorem erdos170.checked_output {n : ℕ} {s : String} {y : ℚ}
    (hy : Portable.Codec.evaluate n s = some y) :
    0 < (y.den:ℤ) ∧ |(y.num:ℝ)/y.den - Short.answer| < (1/2:ℝ)^n := by
  exact Portable.Codec.returned hy

theorem erdos170.effective_limit (c : ℝ) :
    Tendsto (fun N => F N / √N) atTop (𝓝 c) ↔
      ∀ n, |(Rapid.Construct.calculate n:ℝ) - c| < (1/2:ℝ)^n :=
  (erdos170.restricted_iff c).trans (Rapid.Construct.value_iff_error c)

theorem erdos170.determination :
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    (∀ c, Value c ↔ c = Short.answer) ∧
    (∃ a b h w, Solution a b h w ∧ Short.answer = a + (∫ t in Icc b 1, h t) ∧
      IsFiniteMeasure (Profile.measure a h) ∧ SparseRulers.Feasible (Profile.measure a h) ∧
      (Profile.measure a h).real (Icc 0 1) = Short.answer ∧
      Profile.measure a h ≠ reflect (Profile.measure a h) ∧
      ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
        Short.answer ≤ μ.real (Icc 0 1) ∧
        (μ.real (Icc 0 1) = Short.answer ↔
          μ = Profile.measure a h ∨ μ = reflect (Profile.measure a h))) ∧
    (∀ n : ℕ, Short.answer * √((n:ℝ)+1) + 1/exp 1 < (F n:ℝ)+1 ∧
      ⌊Short.answer * √((n:ℝ)+1) + 1/exp 1⌋₊ ≤ F n) ∧
    (∀ n, |(Short.value n:ℝ) - Short.answer| < (1/2:ℝ)^n) ∧
    (∀ n s, |(Short.withFallback n s:ℝ) - Short.answer| < (1/2:ℝ)^n) ∧
    |(Rapid.amount:ℝ) - Short.answer| ≤ 4.14e-75 ∧
    (∀ n, Rapid.Construct.checkTape n (Rapid.Construct.tape n) =
        some (Rapid.Construct.approximation n) ∧
      |(Rapid.Construct.approximation n:ℝ) - Short.answer| < (1/2:ℝ)^n) ∧
    (∀ n, |(Rapid.Construct.calculate n:ℝ) - Short.answer| < (1/2:ℝ)^n) ∧
    (∀ c, Tendsto (fun N => F N / √N) atTop (𝓝 c) ↔
      ∀ n, |(Rapid.Construct.calculate n:ℝ) - c| < (1/2:ℝ)^n) := by
  obtain ⟨a,b,h,w,S,_,i,f,m⟩ := erdos170.restricted_profile
  exact ⟨erdos170.restricted_limit,Short.value_iff,
    ⟨a,b,h,w,S,Short.integral_value S,i,f,m,erdos170.distinct_profiles S,
      fun μ fin hf ↦ ⟨erdos170.restricted_lower μ fin hf,erdos170.restricted_equality S hf⟩⟩,
    fun n ↦ ⟨erdos170.strict_finite n,erdos170.finite_floor n⟩,
    Short.value_error,Short.withFallback_error,Rapid.amount_error,
    fun n ↦ ⟨Rapid.Construct.check_complete n,(Rapid.Construct.accepted n).2.2⟩,
    Rapid.Construct.calculate_error,erdos170.effective_limit⟩

end Erdos170

#check @Erdos170.erdos170.integral_limit
#check @Erdos170.erdos170.checked_output
#check @Erdos170.erdos170.effective_limit
#check @Erdos170.erdos170.determination
#print axioms Ruler170.Exact.Short.answer
#print axioms Ruler170.Exact.Short.value
#print axioms Ruler170.Exact.Short.withFallback
#print axioms Ruler170.Exact.Short.withFallback_error
#print axioms Erdos170.erdos170.integral_limit
#print axioms Erdos170.erdos170.checked_output
#print axioms Erdos170.erdos170.effective_limit
#print axioms Erdos170.erdos170.determination
