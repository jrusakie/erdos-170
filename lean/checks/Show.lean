import Ruler170.Attainment

/-!
Prints the question, the unconditional statements, the analytic hypotheses,
the additional conditional statements and the axioms they use. The output must equal checks/Show.expected.
Run from the package root, after `lake build`:  lake env lean checks/Show.lean
-/

set_option pp.fullNames true
set_option format.width 100

-- The question, as in Google DeepMind Formal Conjectures.
#print Erdos170.PerfectRuler
#print Erdos170.PerfectRulersLengthN
#print Erdos170.TrivialRuler
#print Erdos170.F

-- The variational problem.
#print SparseRulers.Feasible
#print SparseRulers.Reference.feasibleMasses

-- The answer: a series of integer computations, defined without rulers or measures.
#print Erdos170.erdos170.answer
#print Ruler170.value
#print Ruler170.term
#print Ruler170.digit
#print Ruler170.numerator
#print Ruler170.scale
#print Ruler170.cut
#print Ruler170.count
#print Ruler170.statistic
#print Ruler170.lag

-- The limit exists and equals the answer. The answer is the least mass of a feasible measure.
#check (Erdos170.erdos170 :
  Filter.Tendsto (fun N ↦ (Erdos170.F N : ℝ) / √(N : ℝ)) Filter.atTop (nhds Erdos170.erdos170.answer))
#check (Erdos170.erdos170.minimum :
  IsLeast SparseRulers.Reference.feasibleMasses Erdos170.erdos170.answer)
#check Erdos170.erdos170.existing_bounds
#print axioms Erdos170.erdos170
#print axioms Erdos170.erdos170.minimum
#print axioms Erdos170.erdos170.existing_bounds

-- Separate type checks for the conditional theorems. All analytic inputs
-- must appear in the types. The two unconditional theorems above need none.
open MeasureTheory
open scoped Topology
section
variable {a b : ℝ} {h : ℝ → ℝ} (p : Ruler170.Profile a b h)
variable (width : 1-2*b < 2*a^2) (hu : a + (∫ x, h x) ≤ 1.56101782110330)
variable (loc : Ruler170.Reduction.Localized a b h)
include p width in
example : Erdos170.erdos170.answer ≤ a + ∫ x, h x :=
  Erdos170.erdos170.upper_of_profile p width
include p width hu loc in
example : Erdos170.erdos170.answer = a + ∫ x, h x :=
  Erdos170.erdos170.identification p width hu loc
include p width hu loc in
example : Filter.Tendsto (fun N => Erdos170.F N / √N) Filter.atTop (𝓝 (a + ∫ x, h x)) :=
  Erdos170.erdos170.limit_of_estimates p width hu loc
include p hu loc in
example (μ : Measure ℝ) [IsFiniteMeasure μ] (hf : SparseRulers.Feasible μ) :
    a + (∫ x, h x) ≤ μ.real (Set.Icc 0 1) ∧
    (μ.real (Set.Icc 0 1) = a + (∫ x, h x) ↔
      μ = Ruler170.Profile.measure a h ∨
      μ = Ruler170.Reduction.reflect (Ruler170.Profile.measure a h)) :=
  Ruler170.Reduction.global_conclusion p hu loc hf
end
#print axioms Erdos170.erdos170.identification
#print axioms Erdos170.erdos170.limit_of_estimates
#print axioms Ruler170.Reduction.global_conclusion
#print axioms Ruler170.Reduction.estimates_imply_stability
#print axioms Ruler170.Profile.tail_rigidity
#print axioms Ruler170.Endpoint.atom_lower_of_tail


example {a b : ℝ} {h : ℝ → ℝ} (p : Ruler170.Profile a b h)
    (ha : |a - 0.6266| ≤ 0.017) (hb : 0.160103 ≤ b) (hu : a + (∫ x, h x) ≤ 1.56101782110330)
    (H : Ruler170.Dual.Certificates a b h) :
    Erdos170.erdos170.answer = a + (∫ x, h x) ∧
    Filter.Tendsto (fun N => Erdos170.F N / √N) Filter.atTop (𝓝 (a + ∫ x, h x)) ∧
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      a + (∫ x, h x) ≤ μ.real (Set.Icc 0 1) ∧
      (μ.real (Set.Icc 0 1) = a + (∫ x, h x) ↔
       μ = Ruler170.Profile.measure a h ∨
       μ = Ruler170.Reduction.reflect (Ruler170.Profile.measure a h)) :=
  Erdos170.erdos170.from_certificates p ha hb hu H
#print axioms Erdos170.erdos170.from_certificates
#print axioms Ruler170.Dual.half
#print axioms Ruler170.Dual.kernel_moment
#print axioms Ruler170.Dual.localize
#print axioms Ruler170.Dual.discrepancy
#print axioms Ruler170.Identity.assemble
#print axioms Ruler170.Identity.Terms.identity
#print axioms Ruler170.Identity.Terms.cancel
#print axioms Ruler170.Translation.pointwise
#print axioms Ruler170.Translation.integrate
#print axioms Ruler170.Translation.gap
#print axioms Ruler170.Translation.excess

-- The independently obtained prefix needs no analytic input.
#check (Erdos170.erdos170.prefix :
    1.56027794204 < Erdos170.erdos170.answer ∧ Erdos170.erdos170.answer < 1.563 ∧
    ⌊100*Erdos170.erdos170.answer⌋ = 156 ∧
    Ruler170.numerator 0 = 2 ∧ Ruler170.digit 0 = -1 ∧ Ruler170.digit 1 = 0)
#print axioms Erdos170.erdos170.prefix

-- The following definitions make explicit what is fixed, what has to be
-- supplied and what is calculated. No executable numerical certificate
-- is imported by Lean. The local and global hypotheses are separate.
#print Ruler170.Stationary.number
#print Ruler170.Stationary.Value
#print Ruler170.Stationary.Solution
#print Ruler170.Stationary.Candidate
#print Ruler170.Stationary.Adjoint
#print Ruler170.Stationary.Tables
#print Ruler170.Stationary.Series.Narrow
#print Ruler170.Stationary.Hundred
#print Ruler170.Stationary.Places
#print Ruler170.Branches.Certificate
#print Ruler170.Branches.Checks
#print Ruler170.Borel.BlockTests
#print Ruler170.Borel.Setting.Charges
#print Ruler170.Borel.Setting.Estimates
#print Ruler170.Stationary.Series.algorithm
#print Ruler170.Stationary.Series.code
#print Ruler170.Stationary.Series.bit
#print Ruler170.Stationary.Series.summand
#print Ruler170.Stationary.Series.expansion

#check Erdos170.erdos170.equation_upper
#check Erdos170.erdos170.hundred_upper
#check Erdos170.erdos170.by_equations
#check Erdos170.erdos170.algorithm
#check Erdos170.erdos170.analytic_value
#check Erdos170.erdos170.series_by_equations
#print axioms Erdos170.erdos170.equation_upper
#print axioms Erdos170.erdos170.hundred_upper
#print axioms Erdos170.erdos170.by_equations
#print axioms Erdos170.erdos170.algorithm
#print axioms Erdos170.erdos170.analytic_value
#print axioms Erdos170.erdos170.series_by_equations

section
open Erdos170 Ruler170.Stationary
variable {H V P : ℝ → ℝ} (trial : Series.Narrow H V P)
variable (loc : Ruler170.Branches.Certificate) (blocks : Ruler170.Borel.BlockTests)
include trial in
example (n : ℕ) : |Series.algorithm H n - number| < (1/2:ℝ)^n :=
  trial.accuracy n

include trial loc blocks in
example : erdos170.answer = Series.expansion H ∧
    Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 (Series.expansion H)) ∧
    (∀ n, -1 ≤ Series.bit H n ∧ Series.bit H n ≤ 1) ∧
    HasSum (Series.summand H) (erdos170.answer - 2) ∧
    Summable (fun n => |Series.summand H n|) ∧
    ∀ n : ℕ, |2 + ∑ i ∈ Finset.range n, Series.summand H i - erdos170.answer| <
      (2147483649 / 4294967296) / 2^n :=
  erdos170.series_by_equations loc blocks trial

include trial loc blocks in
example {u s : ℝ} {g q : ℝ → ℝ} (fine : Hundred u s g q) :
    erdos170.answer = number ∧
    Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 number) ∧
    (∃! c, Value c) ∧ Places number ∧
    (∀ n, |Series.algorithm H n - number| < (1/2:ℝ)^n) ∧
    ∃ a b h w, Solution a b h w ∧ number = mass a h ∧
      ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
        number ≤ μ.real (Set.Icc 0 1) ∧
        (μ.real (Set.Icc 0 1) = number ↔
          μ = Ruler170.Profile.measure a h ∨
          μ = Ruler170.Reduction.reflect (Ruler170.Profile.measure a h)) :=
  erdos170.analytic_value loc blocks trial fine
end
-- A separate direct polynomial trial. No data-file, local or global hypothesis.
#check Erdos170.erdos170.quintic
#print axioms Erdos170.erdos170.quintic

-- The two equivalent definitions in the reviewed Short170 series.
#print Ruler170.Arithmetic.u
#print Ruler170.Arithmetic.delta
#check Ruler170.Arithmetic.u_eq
#check Ruler170.Arithmetic.delta_eq

-- Executable over ℚ. The equality of the block sums is a theorem.
#print Ruler170.Regroup.choose
#print Ruler170.Regroup.state
#print Ruler170.Regroup.Old
#print Ruler170.Regroup.Readout
#check Ruler170.Regroup.recover
#check Ruler170.Regroup.old
#check Ruler170.Regroup.short
#check Ruler170.Regroup.six_blocks
#check Erdos170.erdos170.read135
#check Erdos170.erdos170.read327
#check Erdos170.erdos170.regroup
#print axioms Ruler170.Regroup.recover
#print axioms Ruler170.Regroup.old
#print axioms Ruler170.Regroup.six_blocks
#print axioms Erdos170.erdos170.read135
#print axioms Erdos170.erdos170.read327
#print axioms Erdos170.erdos170.regroup

-- Stronger integer bounds and selective readings.
#check Ruler170.Balanced.projection
#check Ruler170.Balanced.quadratic
#check Ruler170.Balanced.asymmetric
#check Ruler170.Balanced.seven
#print Ruler170.Balanced.inspect
#print Ruler170.Balanced.readAt
#print Ruler170.Balanced.signed
#print Ruler170.Balanced.Reads
#check Ruler170.Balanced.unbounded
#check Erdos170.erdos170.frequent
#check Erdos170.erdos170.individuals
#print axioms Ruler170.Balanced.projection
#print axioms Ruler170.Balanced.asymmetric
#print axioms Ruler170.Balanced.seven
#print axioms Ruler170.Balanced.unbounded
#print axioms Erdos170.erdos170.frequent
#print axioms Erdos170.erdos170.individuals
