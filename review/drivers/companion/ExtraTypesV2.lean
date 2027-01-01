module
import Ruler170.WeightLimit

/- Statements for obligations beyond the 112 original targets. -/
open Real MeasureTheory Set Filter
open scoped Topology
open Ruler170 SparseRulers
open Ruler170.Localization.Drift
noncomputable section
namespace AdditionalTests

def eligible (N : ℕ) (A : Finset ℕ) : Prop :=
  (∀ a ∈ A, a ≤ N) ∧ (∀ d, 0 < d → d ≤ N → ∃ a ∈ A, a + d ∈ A)

def measureCondition (μ : Measure ℝ) : Prop :=
  μ (Icc (0:ℝ) 1)ᶜ = 0 ∧ volume.restrict (Icc (-1:ℝ) 1) ≤ μ.conv (μ.map (fun x ↦ -x))

example : IsRuler = eligible := rfl
example : Feasible = measureCondition := rfl

example : ∀ N A, A ∈ Question.PerfectRulersLengthN N ↔ eligible N A ∧ A.Nonempty :=
  @Erdos170.membership
example : ∀ N, Question.F N = Reference.F N :=
  @Erdos170.minimum_eq
example : ∀ A, A ∈ Question.PerfectRulersLengthN 0 ↔ A = {0} :=
  @Erdos170.zero_only
example : ∀ {N A}, A ∈ Question.PerfectRulersLengthN N → 0 ∈ A ∧ N ∈ A :=
  @Erdos170.endpoints
example : ∀ x : ℝ, Erdos170.Target x ↔
    Tendsto (fun n : ℕ => (Reference.F n:ℝ) / Real.sqrt n) atTop (𝓝 x) :=
  @Erdos170.target_eq

example : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], measureCondition μ → ∀ {ε : ℝ}, 0 < ε →
    ∀ L : ℕ, ∃ N > L, ∃ A : Finset ℕ, eligible N A ∧
      (A.card : ℝ)^2 ≤ ((μ.real (Icc 0 1))^2 + ε) * N :=
  @SparseRulers.feasible_to_rulers
example : ∀ {s : ℕ}, 0 < s → ∀ A : Finset ℕ, eligible s A →
    ∀ᶠ N : ℕ in atTop, (Reference.F N:ℝ) / Real.sqrt N ≤ ((A.card:ℝ)+7) / Real.sqrt s :=
  @Reference.eventually_product
example : Tendsto (fun N : ℕ => (Reference.F N:ℝ) / Real.sqrt N) atTop
    (𝓝 Reference.rulerConstant) :=
  @Reference.tendsto_ruler_minimum
example : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], measureCondition μ →
    Reference.rulerConstant ≤ μ.real (Icc 0 1) :=
  @Reference.rulerConstant_le_mass
example : ∀ {N : ℕ}, 0 < N → ∀ {A}, eligible N A →
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ measureCondition μ ∧
      μ.real (Icc 0 1) ≤ ((A.card:ℝ)+2)/Real.sqrt ((N:ℝ)+1) :=
  @Reference.measure_of_ruler
example : Reference.rulerConstant =
    sInf {x : ℝ | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ measureCondition μ ∧ μ.real (Icc 0 1) = x} :=
  @Reference.rulerConstant_eq_inf

example : Enclose.Residuals := @Enclose.verified_residuals
example : Focus.Lite.Closed Focus.Lite.initPage → AtFive Exact.Short.answer :=
  @Focus.Lite.to_five
example : Exclusion := @local_exclusion
example : AtFive Exact.Short.answer → ∀ μ : Measure ℝ, IsFiniteMeasure μ →
    measureCondition μ → Exact.Short.answer ≤ μ.real (Icc 0 1) :=
  @Erdos170.erdos170.marked_lower
example : ∀ {a b : ℝ} {h w : ℝ → ℝ}, Stationary.Solution a b h w → ∀ t, h t ≤ 1.6 :=
  @Stationary.Solution.h_top
example : ∀ μ : Measure ℝ, IsFiniteMeasure μ →
    measureCondition μ → Question.erdos170.answer ≤ μ.real (Icc 0 1) :=
  @Erdos170.erdos170.restricted_lower
example : ∀ n : ℕ, |(Rapid.Construct.calculate n : ℝ) - Question.erdos170.answer| < (1/2:ℝ)^n :=
  @Rapid.Construct.calculate_error
example : Arithmetic.u 0 = 2 ∧ Arithmetic.u 1 = 3 ∧ Arithmetic.u 2 = 6 ∧ Arithmetic.u 3 = 12 ∧
    Arithmetic.u 4 = 25 ∧ Arithmetic.u 5 = 50 ∧ Arithmetic.u 6 = 100 ∧ Arithmetic.u 7 = 200 ∧
    Arithmetic.delta 0 = -1 ∧ Arithmetic.delta 1 = 0 ∧ Arithmetic.delta 2 = 0 ∧
    Arithmetic.delta 3 = 1 ∧ Arithmetic.delta 4 = 0 ∧ Arithmetic.delta 5 = 0 ∧
    Arithmetic.delta 6 = 0 :=
  @Ruler170.Balanced.seven

end AdditionalTests
set_option pp.fullNames true
#check @Ruler170.Balanced.seven
#check @Ruler170.Weights.determination
#check @Ruler170.Question.erdos170
