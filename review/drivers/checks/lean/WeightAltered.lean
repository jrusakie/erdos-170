module

import Ruler170.WeightLimit

/-!
Independent checks of the finite optimization problem, the generic theorem,
the application and the types of its consequences. This file is not imported
by the mathematical development.
-/

open Filter MeasureTheory Real Set
open scoped Topology

noncomputable section
namespace WeightSpec
open Ruler170

abbrev Row (m : ℕ) :=
  Fin (2*m^2+1) × (Fin m → Fin (2*m^2+1))

def entry {m : ℕ} (u : Row m) (i : ℕ) : ℕ :=
  if h : i < m then (u.2 ⟨i,h⟩).val else 0

def valid (m A : ℕ) (v : ℕ → ℕ) : Prop :=
  (∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m, i ≤ j → v i ≤ v j) ∧
  ∀ j ∈ Finset.range m,
    m^3 ≤ A * v j + ∑ i ∈ Finset.range (m-(j+1)), v i * v (i+(j+1))

instance (m A : ℕ) (v : ℕ → ℕ) : Decidable (valid m A v) := by
  unfold valid
  infer_instance

def feasible (m : ℕ) :=
  (Finset.univ : Finset (Row m)).filter (fun u ↦ valid m u.1.val (entry u))

def amounts (m : ℕ) :=
  (feasible m).image (fun u ↦ u.1.val + ∑ i ∈ Finset.range m, entry u i)

example (m A : ℕ) (v : ℕ → ℕ) : Weights.Valid m A v = valid m A v := rfl
example (m : ℕ) : Weights.words m = feasible m := rfl
example (m : ℕ) : Weights.costs m = amounts m := rfl

theorem exists_row (m : ℕ) : (amounts m).Nonempty :=
  @Weights.available m

def D (m : ℕ) := (amounts m).min' (exists_row m)
def increment (i : ℕ) : ℚ := ((4*D (2^i) - D (2^(i+1)) : ℕ) : ℚ) / 4^(i+1)
def approximation (n : ℕ) := (D (2^(n+2)) : ℚ) / ((2^(n+2) : ℕ) : ℚ)^2
def value : ℝ := 2 - ∑' i, (increment i : ℝ)

example : Weights.minimum = D := rfl
example : Weights.term = increment := rfl
example : Weights.simple = approximation := rfl
example : Weights.answer = value := rfl

abbrev Target (F : ℕ → ℕ) (x : ℝ) :=
  Tendsto (fun n : ℕ ↦ (F n : ℝ) / Real.sqrt n) atTop (𝓝 x)

abbrev Lower (c : ℝ) :=
  ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ → c ≤ μ.real (Icc 0 1)

abbrev Peak :=
  ∀ {a b : ℝ} {h w : ℝ → ℝ}, Stationary.Solution a b h w → ∀ t, h t ≤ 1.6

abbrev Tests (x : ℝ) :=
  ∀ m : ℕ, 0 < m → 5*(D m:ℝ) - 13*m < 5*x*m^2 ∧ x*m^2 ≤ D m

abbrev Approximates (x : ℝ) :=
  ∀ n : ℕ, |(approximation n:ℝ) - x| < (1/2:ℝ)^n

abbrev Terms (c : ℝ) :=
  HasSum (fun i ↦ (increment i : ℝ)) (2-c) ∧
  Summable (fun i ↦ |(increment i : ℝ)|) ∧
  ∀ n : ℕ, 0 ≤ (2 - ∑ i ∈ Finset.range n, (increment i:ℝ)) - c ∧
    (2 - ∑ i ∈ Finset.range n, (increment i:ℝ)) - c < (13/5)/2^n

example : ∀ F c, Lower c → Stationary.Value c → Peak → Target F c → Weights.Evaluation F c :=
  @Weights.rule

example : ∀ {F c}, Weights.Evaluation F c → value = c :=
  @Weights.Evaluation.value
example : ∀ {F c}, Weights.Evaluation F c → Target F value :=
  @Weights.Evaluation.limit
example : ∀ {F c}, Weights.Evaluation F c → ∀ {m : ℕ}, 0 < m →
    (((D m : ℚ)/m^2 : ℚ):ℝ) - (13/5)/m < c ∧ c ≤ (((D m : ℚ)/m^2 : ℚ):ℝ) :=
  @Weights.Evaluation.interval
example : ∀ {F c}, Weights.Evaluation F c → Approximates c :=
  @Weights.Evaluation.every
example : ∀ {F c}, Weights.Evaluation F c → Terms c :=
  @Weights.Evaluation.expansion
example : ∀ {F c}, Weights.Evaluation F c → ∀ x : ℝ, Target F x ↔ Approximates x :=
  @Weights.Evaluation.elementary
example : ∀ {F c}, Weights.Evaluation F c → ∀ x : ℝ, Target F x ↔ Tests x :=
  @Weights.Evaluation.criterion

example : Weights.Evaluation Question.F Exact.Short.answer :=
  @Weights.determination
example : Target Question.F value :=
  @Weights.limit
example : ∀ x : ℝ, Target Question.F x ↔ Approximates x :=
  @Weights.elementary
example : ∀ x : ℝ, Target Question.F x ↔ Tests x :=
  @Weights.integer_criterion

example : Erdos170.F = Question.F := rfl

def backward (m A : ℕ) (v : ℕ → ℕ) : Prop :=
  (∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m, i ≤ j → v j ≤ v i) ∧
  ∀ j ∈ Finset.range m,
    m^3 ≤ A * v j + ∑ i ∈ Finset.range (m-(j+1)), v i * v (i+(j+1))


example (m A : ℕ) (v : ℕ → ℕ) : Weights.Valid m A v = backward m A v :=
  rfl
def lastLag (m A : ℕ) (v : ℕ → ℕ) : Prop :=
  (∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m, i ≤ j → v i ≤ v j) ∧
  ∀ j ∈ Finset.range (m-1),
    m^3 ≤ A * v j + ∑ i ∈ Finset.range (m-(j+1)), v i * v (i+(j+1))


example (m A : ℕ) (v : ℕ → ℕ) : Weights.Valid m A v = lastLag m A v :=
  rfl
def square (m A : ℕ) (v : ℕ → ℕ) : Prop :=
  (∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m, i ≤ j → v i ≤ v j) ∧
  ∀ j ∈ Finset.range m,
    m^2 ≤ A * v j + ∑ i ∈ Finset.range (m-(j+1)), v i * v (i+(j+1))


example (m A : ℕ) (v : ℕ → ℕ) : Weights.Valid m A v = square m A v :=
  rfl
abbrev StrictTests (x : ℝ) :=
  ∀ m : ℕ, 0 < m → 5*(D m:ℝ) - 13*m < 5*x*m^2 ∧ x*m^2 < D m


example : ∀ x : ℝ, Target Question.F x ↔ StrictTests x :=
  @Weights.integer_criterion

example : Target Question.F value :=
  @id (False → Target Question.F value) (fun _ => @Weights.limit)

example : Tendsto (fun n : ℕ ↦ (Question.F (2*n) : ℝ) / Real.sqrt (2*n : ℕ)) atTop (𝓝 value) :=
  @Weights.limit

end WeightSpec

#print axioms WeightSpec.exists_row
#print axioms WeightSpec.value
#check @Ruler170.Weights.integer_criterion
