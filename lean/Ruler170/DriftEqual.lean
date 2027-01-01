module

public import Ruler170.DriftComplete
public import Ruler170.JointOmission

/-! La localización sólo necesita la masa exacta de la candidata.
La comparación local se usa en la medida estrictamente más ligera. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Localization.Drift
open SparseRulers Reduction Borel Branches Harmonic.Laplace Harmonic.Laplace.Extra

def AtMass (C : ℝ) : Prop :=
  ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], Feasible ν → ν.real (Icc 0 1) = C →
    0 < ν {0.01} → 0 < ν {1/2} → LeftMass ν → Land ν ⟨18,2200,3000⟩ →
    InArc ν ⟨30,2023,3523⟩ → Seven ν

theorem AtMass.below {C : ℝ} (l : AtMass C) (cut : C^2 ≤ 2.43677664)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (lt : μ.real (Icc 0 1) < C) (hl : LeftMass μ) (x : 0 < μ {0.01}) : Seven μ := by
  obtain ⟨ν,fin,hn,sub,same,e,c⟩ := complete_mass hf lt
  have h : (ν.real (Icc 0 1))^2 ≤ 2.43677664 := by rwa [e]
  have L : LeftMass ν := LE.le.trans hl (Bands.smaller sub _)
  have p := l ν hn e (x.trans_le (sub _)) c L (first18 hn h L) (hull30 hn h L)
  exact p.trim hf hn sub same

theorem AtMass.exclude {C : ℝ} (l : AtMass C) (cut : C^2 ≤ 2.43677664) (cmp : Compare)
    {a b : ℝ} {h w : ℝ → ℝ} (S : Stationary.Solution a b h w)
    (eq : C = a + (∫ t, h t)) {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (lt : μ.real (Icc 0 1) < C) (hl : LeftMass μ) (x : 0 < μ {0.01}) : False := by
  have z := l.below cut hf lt hl x
  have T := Enclose.verified_residuals.narrow.toTables
  obtain ⟨al,au,bl,bu⟩ := T.narrow S
  obtain ⟨p,V⟩ := (T.variation S.1).exists
  have d := z.core hf al au bl bu
  have hi : 0 < initial μ := lt_of_lt_of_le (by norm_num) d.low
  let s : Setting := ⟨μ,inferInstance,hf.1,hi,a,b,h,w,p,S,V⟩
  apply lt.not_ge
  rw [eq]
  exact cmp s hf d (variance_pos_of_atom hf hi x)

end Ruler170.Localization.Drift

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.PolynomialTrial Ruler170.Wirtinger.Trace
open Ruler170.Shares Ruler170.Reduction Ruler170.Branches.Trees.RootArc
open Ruler170.Wirtinger.Trace.IntegerAxes Ruler170.Localization.Drift Ruler170.Branches

theorem erdos170.fixed_mass_lower (l : AtMass Short.answer) (cmp : Compare) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) := by
  have T := Enclose.verified_residuals.narrow.toTables
  obtain ⟨a,b,h,w,S,H⟩ := T.select.1
  have upper := T.arc.enclosure.2.1
  rw [H] at upper
  have eq : Short.answer = a + (∫ t, h t) := by
    rw [Enclose.verified_residuals.answer_eq,H]
    rfl
  have cut : Short.answer^2 ≤ 2.43677664 := by
    rw [eq]
    have hcut := Assembly.cutoff (mass_pos S.1.profile) upper
    change 0.00000000219 < 2.43677664 - (a + (∫ t, h t))^2 at hcut
    linarith only [hcut]
  apply lower_of_atoms
  intro μ fin hf left right
  by_contra! lt
  have hc := (pow_le_pow_left₀ measureReal_nonneg lt.le 2).trans cut
  rcases endpoint hf hc with hl|hr
  · exact l.exclude cut cmp S eq hf lt hl left
  have r : LeftMass (reflect μ) := (exchange μ).mp (by
    rw [RightMass,show (1:ℝ)-0.1 = 0.9 by norm_num]
    exact hr)
  exact l.exclude cut cmp S eq (reflect_feasible hf) (by rwa [mass_reflect])
    r (reflect_atom right)

theorem erdos170.fixed_mass_value (l : AtMass Short.answer)
    (test : ∀ r ∈ Second, UpperTest ((plan chosenTable).sign 0.6219 r))
    (f : Affine.ValueFamilies chosen) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.value_from_lower
    (erdos170.fixed_mass_lower l (erdos170.compare_joint test Panels.chosen_bounds f))

end Erdos170
open Erdos170 Ruler170.Localization.Drift
#print AtMass
#check @AtMass.below
#check @erdos170.fixed_mass_lower
#check @erdos170.fixed_mass_value
#print axioms AtMass.below
#print axioms AtMass.exclude
#print axioms erdos170.fixed_mass_lower
#print axioms erdos170.fixed_mass_value
