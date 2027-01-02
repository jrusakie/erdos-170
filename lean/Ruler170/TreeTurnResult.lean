module

public import Ruler170.TreeTurnProof1
public import Ruler170.TreeTurnProof2
public import Ruler170.TreeTurnProof3
public import Ruler170.TreeTurnProof4
public import Ruler170.TreeTurnProof5
public import Ruler170.TreeTurnProof6
public import Ruler170.TreeTurnProof7
public import Ruler170.TraceBoundedResult

/-!
# An unconditional choice of endpoint and its use for the value

The sector of the ninth quarter-tone can be chosen by reflection even
for singular measures. The left mass bound holds throughout the positive
semicircle. The remaining localization question starts after this choice.
-/

@[expose] public section
open Real MeasureTheory Set
open scoped Topology
noncomputable section

namespace Ruler170.Branches.Trees.RootArc
open Ruler170.Borel Harmonic SparseRulers Reduction Turn

theorem nine : Nine := by
  intro i
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact solved1
  · exact solved2
  · exact solved3
  · exact solved4
  · exact solved5
  · exact solved6
  · exact solved7
  · exact solved8
  · exact solved9

theorem left_of_sector {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) (s : sector μ tone (π/2) (π/2)) :
    0.5 ≤ μ.real (Ico 0 0.1) :=
  left_of_nine nine hf hc s

theorem endpoint {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) :
    0.5 ≤ μ.real (Ico 0 0.1) ∨ 0.5 ≤ μ.real (Ioc 0.9 1) := by
  rcases positive_sector μ tone with s|s
  · exact Or.inl (left_of_sector hf hc s)
  have cut : ((reflect μ).real (Icc 0 1))^2 ≤ 2.43677664 := by
    rw [mass_reflect]
    exact hc
  have h := (exchange μ).mpr (left_of_sector (reflect_feasible hf) cut s)
  rw [RightMass,show (1:ℝ)-0.1 = 0.9 by norm_num] at h
  exact Or.inr h

end Ruler170.Branches.Trees.RootArc

namespace Erdos170
open Filter Ruler170 Ruler170.Exact Ruler170.PolynomialTrial Ruler170.Wirtinger.Trace
open Ruler170.Shares Ruler170.Borel Ruler170.Stationary Ruler170.Branches.Trees.RootArc

theorem erdos170.endpoint_lower (l : Localization.AfterLeft)
    {A : Axes} {Y : Test}
    (g : (referencePlan A (normalizeY b₀ Y)).LowGeometry)
    (f : ∀ v ∈ Ioc (0:ℝ) 0.0000163,
      ∃ (k : Tilt) (p : Profiles k), p.Admissible v ∧ Affine.Line (commonSource A Y) p v) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) :=
  erdos170.common_lower nine l g f

theorem erdos170.endpoint_value (l : Localization.AfterLeft)
    {A : Axes} {Y : Test}
    (g : (referencePlan A (normalizeY b₀ Y)).LowGeometry)
    (f : ∀ v ∈ Ioc (0:ℝ) 0.0000163,
      ∃ (k : Tilt) (p : Profiles k), p.Admissible v ∧ Affine.Line (commonSource A Y) p v) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.value_from_lower (erdos170.endpoint_lower l g f)

end Erdos170
open Ruler170.Branches.Trees.RootArc Erdos170
#check @nine
#check @left_of_sector
#check @endpoint
#check @erdos170.endpoint_lower
#check @erdos170.endpoint_value
#print axioms nine
#print axioms endpoint
#print axioms erdos170.endpoint_lower
#print axioms erdos170.endpoint_value
