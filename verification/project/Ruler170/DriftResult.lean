module

public import Ruler170.DriftSeven
public import Ruler170.FourierHigh
public import Ruler170.ValueResult

/-! Del criterio de siete filas a la sucesión oficial, sin invocar la clasificación de igualdad. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Localization.Drift
open SparseRulers Reduction Borel Branches Harmonic.Laplace Harmonic.Laplace.Extra

def Localize : Prop :=
  ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], Feasible μ → (μ.real (Icc 0 1))^2 ≤ 2.43677664 →
    LeftMass μ → Land μ ⟨18,2200,3000⟩ → InArc μ ⟨30,2023,3523⟩ → Seven μ

def Compare : Prop :=
  ∀ s : Setting, Feasible s.μ → Core s.a s.b s.μ → 0 < s.V → s.m ≤ s.μ.real (Icc 0 1)

theorem at_left (loc : Localize) (cmp : Compare)
    {a b : ℝ} {h w : ℝ → ℝ} (S : Stationary.Solution a b h w)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) (hl : LeftMass μ) (x : 0 < μ {0.01}) :
    a + (∫ t, h t) ≤ μ.real (Icc 0 1) := by
  have z := loc μ hf hc hl (first18 hf hc hl) (hull30 hf hc hl)
  have T := Enclose.verified_residuals.narrow.toTables
  obtain ⟨al,au,bl,bu⟩ := T.narrow S
  obtain ⟨p,V⟩ := (T.variation S.1).exists
  have d := z.core hf al au bl bu
  have hi : 0 < initial μ := lt_of_lt_of_le (by norm_num) d.low
  let s : Setting := ⟨μ,inferInstance,hf.1,hi,a,b,h,w,p,S,V⟩
  exact cmp s hf d (variance_pos_of_atom hf hi x)

end Ruler170.Localization.Drift

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.PolynomialTrial Ruler170.Wirtinger.Trace
open Ruler170.Shares Ruler170.Reduction Ruler170.Branches.Trees.RootArc
open Ruler170.Wirtinger.Trace.IntegerAxes Ruler170.Localization.Drift Ruler170.Branches

theorem erdos170.seven_lower (loc : Localize) (cmp : Compare) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) := by
  have T := Enclose.verified_residuals.narrow.toTables
  obtain ⟨a,b,h,w,S,H⟩ := T.select.1
  have upper := T.arc.enclosure.2.1
  rw [H] at upper
  rw [Enclose.verified_residuals.answer_eq,H]
  apply lower_of_atoms
  intro μ fin hf left right
  by_cases cut : (μ.real (Icc 0 1))^2 ≤ 2.43677664
  · rcases endpoint hf cut with l|r
    · exact at_left loc cmp S hf cut l left
    have h' : ((reflect μ).real (Icc 0 1))^2 ≤ 2.43677664 := by
      rwa [mass_reflect]
    have r' : LeftMass (reflect μ) := (exchange μ).mp (by
      rw [RightMass,show (1:ℝ)-0.1 = 0.9 by norm_num]
      exact r)
    exact (at_left loc cmp S (reflect_feasible hf) h' r' (reflect_atom right)).trans_eq
      (mass_reflect μ)
  exact (Assembly.above_cutoff (mass_pos S.1.profile) upper measureReal_nonneg
    (lt_of_not_ge cut)).le

theorem erdos170.seven_value (loc : Localize) (cmp : Compare) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.value_from_lower (erdos170.seven_lower loc cmp)

theorem erdos170.compare_of_bounds {J : (plan chosenTable).JetData} (h : J.Bounds)
    (tests : ∀ r ∈ Second, UpperTest ((plan chosenTable).sign 0.6219 r))
    (f : Affine.ValueFamilies chosen) : Compare :=
  f.local_mass (IntegerAxes.geometry h tests)

end Erdos170
open Erdos170 Ruler170.Localization.Drift
#print Localize
#print Compare
#check @erdos170.seven_lower
#check @erdos170.seven_value
#check @erdos170.compare_of_bounds
#print axioms erdos170.seven_lower
#print axioms erdos170.seven_value
#print axioms erdos170.compare_of_bounds
