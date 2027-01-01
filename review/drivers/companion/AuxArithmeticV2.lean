module
import Ruler170.WeightLimit

/- No theorem or definition here is imported into the mathematical development.
   Test the included parameters and connect the balanced digits to the new answer. -/
open Real MeasureTheory Set Ruler170
open Ruler170.Stationary
open scoped Topology

noncomputable section
namespace ArithmeticAudit

abbrev lower (c : ℝ) :=
  ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ → c ≤ μ.real (Icc 0 1)
abbrev reached (c : ℝ) :=
  ∃ (a b : ℝ) (h : ℝ → ℝ), Candidate a b h ∧ c = Stationary.mass a h
abbrev ratio (m : ℕ) := (Weights.minimum m : ℚ) / m^2

example : ∀ {m : ℕ}, 0 < m → Weights.minimum (2*m) ≤ 4*Weights.minimum m :=
  @Weights.minimum_double
example : ∀ {a b : ℝ} {h : ℝ → ℝ}, Candidate a b h →
    Integrable (phi h) ∧ (∫ t, phi h t) = (∫ x, h x)^2 :=
  @Weights.integral_phi
example : ∀ {a b : ℝ} {h : ℝ → ℝ}, Candidate a b h → 2+a^2 ≤ (Stationary.mass a h)^2 :=
  @Weights.off_diagonal
example : ∀ {a b : ℝ} {h : ℝ → ℝ}, Candidate a b h → 3/2 < Stationary.mass a h :=
  @Weights.coarse
example : ∀ {m : ℕ} {a b : ℝ} {h : ℝ → ℝ}, Candidate a b h → h 1 ≤ 1.6 →
    3/2 < Stationary.mass a h → 0 < m → (ratio m:ℝ) < Stationary.mass a h + (13/5)/m :=
  @Weights.improved
example : ∀ {c : ℝ}, lower c → reached c → ∀ x : ℝ,
    x = c ↔ ∀ n : ℕ, |(ratio (2^(n+2)):ℝ) - x| < (1/2:ℝ)^n :=
  @Weights.identifies
example : ∀ n : ℕ, (Weights.term n:ℝ) = (ratio (2^n):ℝ) - (ratio (2^(n+1)):ℝ) :=
  @Weights.jump
example : ∀ {c : ℝ}, lower c → reached c → HasSum (fun n ↦ (Weights.term n:ℝ)) (2-c) :=
  @Weights.series

example : Ruler170.value = SparseRulers.Reference.rulerConstant :=
  @Ruler170.value_eq
example : Ruler170.value = (Arithmetic.u 0:ℝ) + ∑' n, (Arithmetic.delta n:ℝ)/2^(n+1) :=
  @Arithmetic.formula
example : ∀ n : ℕ, |(Arithmetic.u 0:ℝ) +
    ∑ i ∈ Finset.range n, (Arithmetic.delta i:ℝ)/2^(i+1) - Ruler170.value| ≤ (5/8)/2^n :=
  @Arithmetic.certified

example : Question.erdos170.answer =
    (Arithmetic.u 0:ℝ) + ∑' n, (Arithmetic.delta n:ℝ)/2^(n+1) :=
  (Ruler170.value_eq.trans Erdos170.erdos170.restricted_constant).symm.trans Arithmetic.formula
example (n : ℕ) : |(Arithmetic.u 0:ℝ) +
    ∑ i ∈ Finset.range n, (Arithmetic.delta i:ℝ)/2^(i+1) - Question.erdos170.answer| ≤ (5/8)/2^n := by
  have E : Ruler170.value = Question.erdos170.answer :=
    Ruler170.value_eq.trans Erdos170.erdos170.restricted_constant
  rw [← E]
  exact Arithmetic.certified n

end ArithmeticAudit
set_option pp.fullNames true
#check @Ruler170.Weights.improved
#check @Ruler170.Arithmetic.certified
