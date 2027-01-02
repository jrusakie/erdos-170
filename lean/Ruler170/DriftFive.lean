module

public import Ruler170.DriftMarked

/-! Las cinco pruebas del frente y la negación de una medida marcada. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Localization.Drift
open SparseRulers Ruler170.Windows Ruler170.Reduction Ruler170.Harmonic

open Ruler170.Dual Ruler170.Borel
open scoped Topology

structure Five (μ : Measure ℝ) : Prop where
  low : 0.621922674 ≤ initial μ
  high : initial μ ≤ 0.63028717
  var : variance μ ≤ 0.00001622
  gap : μ.real (Icc 0.05 0.18) + extra μ ≤ 0.004416
  total : μ.real (Icc 0 0.18) + extra μ ≤ 0.63281246

structure LocalBounds (a b : ℝ) (μ : Measure ℝ) : Prop where
  low : 0.621922 ≤ initial μ
  high : initial μ ≤ 0.630288
  diff_lo : -0.0046781 ≤ initial μ - a
  diff_hi : initial μ - a ≤ 0.0036864
  var_le : variance μ ≤ 0.00001622
  gap_lo : 0 ≤ gap μ b
  gap_hi : gap μ b ≤ 0.004416
  total : initial μ + gap μ b ≤ 0.63281246
  small : (cross μ).real (Ioo 0 0.02) / initial μ ≤ 5.70*variance μ

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem Five.of_linear (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    {p v : ℝ} (b : v ≤ 0.00001622) (lo : 0.621922674 ≤ initial μ)
    (hi : initial μ ≤ 0.63028717) (s : second μ p ≤ v * initial μ)
    (g : μ.real (Icc 0.05 0.18) + levy μ v ≤ 0.004416)
    (t : μ.real (Icc 0 0.18) + levy μ v ≤ 0.63281246) : Five μ := by
  have h : 0 < initial μ := lt_of_lt_of_le (by norm_num) lo
  have m := (variance_le h p).trans ((div_le_iff₀ h).mpr s)
  have a := (Ten.eighteen hf hc h (m.trans b)).trans (mul_le_mul_of_nonneg_left m (by norm_num))
  have c := (Ten.twenty hf hc h (m.trans b)).trans (mul_le_mul_of_nonneg_left m (by norm_num))
  have f : extra μ ≤ levy μ v :=
    add_le_add (mul_le_mul_of_nonneg_right a measureReal_nonneg)
      (mul_le_mul_of_nonneg_right c measureReal_nonneg)
  exact ⟨lo,hi,m.trans b,(add_le_add le_rfl f).trans g,(add_le_add le_rfl f).trans t⟩

theorem Five.bounds {a b : ℝ} {h w : ℝ → ℝ} (e : Five μ) (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) (S : Stationary.Solution a b h w) :
    LocalBounds a b μ := by
  obtain ⟨al,au,_,bu⟩ := Enclose.verified_residuals.narrow.toTables.narrow S
  have i : 0 < initial μ := lt_of_lt_of_le (by norm_num) e.low
  obtain ⟨g,t⟩ := joint i bu
  have z (y : ℝ) : 0 ≤ probability μ y := div_nonneg measureReal_nonneg i.le
  have E : 0 ≤ extra μ :=
    add_nonneg (mul_nonneg (z _) measureReal_nonneg) (mul_nonneg (z _) measureReal_nonneg)
  refine ⟨by linarith only [e.low],by linarith only [e.high],by linarith only [e.low,au],
    by linarith only [e.high,al],e.var,?_,g.trans e.gap,t.trans e.total,
    Ten.short hf hc i e.var ((le_add_of_nonneg_right E).trans e.gap)⟩
  rw [gap_eq]
  exact div_nonneg measureReal_nonneg i.le

theorem support_start (s : Setting) : 0.16019 ≤ s.b := by
  have z := (Enclose.verified_residuals.narrow.toTables.arc.locate s.sol).2.2.2.1
  unfold Stationary.b₀ at z
  linarith only [z]

def AtFive (C : ℝ) : Prop :=
  ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], Marked C ν → Five ν

def Exclusion : Prop :=
  ∀ s : Setting, Marked s.m s.μ → LocalBounds s.a s.b s.μ → 0 < s.V → False

theorem AtFive.exclude {C : ℝ} (l : AtFive C) (cut : C^2 ≤ 2.43677664) (cmp : Exclusion)
    {a b : ℝ} {h w : ℝ → ℝ} (S : Stationary.Solution a b h w)
    (eq : C = a + (∫ t, h t)) (hf : Feasible μ)
    (lt : μ.real (Icc 0 1) < C) : False := by
  obtain ⟨ν,i,g⟩ := mark_counterexample cut hf lt
  have d := (l ν g).bounds g.feasible g.cut S
  obtain ⟨p,V⟩ := (Enclose.verified_residuals.narrow.toTables.variation S.1).exists
  have hi : 0 < initial ν := lt_of_lt_of_le (by norm_num) d.low
  let s : Setting := ⟨ν,i,g.feasible.1,hi,a,b,h,w,p,S,V⟩
  have D : Marked s.m s.μ := (show C = s.m from eq) ▸ g
  exact cmp s D d (variance_pos_of_atom g.feasible hi g.small)

end Ruler170.Localization.Drift

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.PolynomialTrial Ruler170.Reduction
open Ruler170.Localization.Drift
open scoped Topology
theorem erdos170.five_lower (l : AtFive Short.answer) (cmp : Exclusion) :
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
  intro μ fin hf
  by_contra! h
  exact l.exclude cut cmp S eq hf h

theorem erdos170.five_value (l : AtFive Short.answer) (cmp : Exclusion) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.value_from_lower (erdos170.five_lower l cmp)

end Erdos170
open Erdos170 Ruler170.Localization.Drift
#print LocalBounds
#print Exclusion
#check @Five.of_linear
#check @erdos170.five_value
#print axioms Five.of_linear
#print axioms Five.bounds
#print axioms erdos170.five_value
