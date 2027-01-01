module

public import Ruler170.Rectangles

/-!
# Twelve sets of linear bounds

Only the entries that have to be combined *within* a leaf are tabulated.
The remaining input inequalities can use the same constants on every leaf.
Both localized measures and the reference solution have their own parameters.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Localization
open Windows Reduction Ruler170.Dual

def c₁ : ℝ := 2478679750696125 / 2251799813685248
def c₂ : ℝ := 2689732057758875 / 2251799813685248
def c₃ : ℝ := 180088953902875 / 140737488355328

/-- All entries are rational. Decimal literals denote exact reals. -/
structure Leaf where
  low : ℝ
  pos : ℝ
  sq : ℝ
  fst : ℝ
  f30 : ℝ
  g16 : ℝ
  g18 : ℝ
  top : ℝ
  l18 : ℝ
  l20 : ℝ
  u18 : ℝ
  u20 : ℝ
  u22 : ℝ

namespace Leaf

def delta (L : Leaf) := (c₂-c₁)*L.top + L.u20 - L.l18
def eps (L : Leaf) := (c₃-c₂)*L.top + L.u22 - L.l20
def price (L : Leaf) (x : ℝ) := (L.sq/L.low)/(x-edge-L.pos)^2
def cost (L : Leaf) := L.price 0.18 * L.delta + L.price 0.20 * L.eps

def Valid (L : Leaf) : Prop :=
  0.621922674 ≤ L.low ∧ L.pos < 0.18-edge ∧
  L.sq/L.low ≤ 0.00001622 ∧ L.fst/L.low ≤ 0.007382 ∧
  L.g18 + L.cost ≤ 0.004416 ∧
  c₁*L.top + L.u18 + L.cost ≤ 0.63281246 ∧
  L.g16/(0.03-L.fst/L.low)^2 ≤ 5.70 ∧
  L.f30*L.g16/L.low ≤ 0.00007912

/-- The window, step and moment inequalities that depend on the leaf.
The last two are folded slack bounds. -/
structure Tests (L : Leaf) (μ : Measure ℝ) (s₁₆ s₂₀ : ℝ) : Prop where
  low : L.low ≤ initial μ
  sq : second μ L.pos ≤ L.sq
  fst : (∫ x, x ∂front μ) ≤ L.fst
  f30 : μ.real (Icc 0.03 0.16) ≤ L.f30
  g16 : μ.real (Icc 0.05 0.16) ≤ L.g16
  g18 : μ.real (Icc 0.05 0.18) ≤ L.g18
  top : μ.real (Icc 0 0.16) ≤ L.top
  l18 : L.l18 ≤ μ.real (Icc 0 0.18) - c₁*μ.real (Icc 0 0.16)
  l20 : L.l20 ≤ μ.real (Icc 0 0.20) - c₂*μ.real (Icc 0 0.16)
  u18 : μ.real (Icc 0 0.18) - c₁*μ.real (Icc 0 0.16) ≤ L.u18
  u20 : μ.real (Icc 0 0.20) - c₂*μ.real (Icc 0 0.16) ≤ L.u20
  u22 : μ.real (Icc 0 0.22) - c₃*μ.real (Icc 0 0.16) ≤ L.u22
  e16 : s₁₆ ≤ 2*L.low*0.00059053
  e20 : s₂₀ ≤ 2*L.low*0.00024125

abbrev Holds (L : Leaf) (μ : Measure ℝ) := L.Tests μ (waste μ 0.16) (waste μ 0.20)

end Leaf

/-- Linear tests that need no leaf-specific numerical constants. -/
structure Uniform (μ : Measure ℝ) (s₁₆ s₂₀ s₄₀ : ℝ) : Prop where
  upper : initial μ ≤ 0.63028717
  moment : (∫ x, x ∂front μ) ≤ 0.004616
  w15 : μ.real (Icc 0.015 0.16) ≤ initial μ*0.109788
  w20 : μ.real (Icc 0.02 0.16) ≤ initial μ*0.050249
  w25 : μ.real (Icc 0.025 0.16) ≤ initial μ*0.029782
  w30 : μ.real (Icc 0.03 0.16) ≤ initial μ*0.019933
  w35 : μ.real (Icc 0.035 0.16) ≤ initial μ*0.014121
  w40 : μ.real (Icc 0.04 0.16) ≤ initial μ*0.010457
  g16 : μ.real (Icc 0.05 0.16) ≤ 0.004008
  g18 : μ.real (Icc 0.05 0.18) ≤ 0.004031
  g20 : μ.real (Icc 0.05 0.20) ≤ 0.007665
  w60 : μ.real (Icc 0.06 0.16) ≤ 0.002731
  w80 : μ.real (Icc 0.08 0.16) ≤ 0.001507
  w100 : μ.real (Icc 0.10 0.16) ≤ 0.000956
  w120 : μ.real (Icc 0.12 0.16) ≤ 0.000679
  w140 : μ.real (Icc 0.14 0.16) ≤ 0.000645
  s16 : s₁₆ ≤ 0.000735
  s20 : s₂₀ ≤ 0.000301
  s40 : s₄₀ ≤ 0.000095

abbrev Common (μ : Measure ℝ) := Uniform μ (waste μ 0.16) (waste μ 0.20) (waste μ 0.40)

/-- D1 through D10, including the tighter joint upper bound. -/
structure Data (a b : ℝ) (μ : Measure ℝ) : Prop extends
    Uniform μ (waste μ 0.16) (waste μ 0.20) (waste μ 0.40) where
  low : 0.621922 ≤ initial μ
  high : initial μ ≤ 0.630288
  diff_lo : -0.0046781 ≤ initial μ - a
  diff_hi : initial μ - a ≤ 0.0036864
  var_le : variance μ ≤ 0.00001622
  mean_le : centre μ ≤ 0.007382
  tail15 : probability μ 0.015 ≤ 0.109788
  tail20 : probability μ 0.02 ≤ 0.050249
  tail25 : probability μ 0.025 ≤ 0.029782
  tail30 : probability μ 0.03 ≤ 0.019933
  tail35 : probability μ 0.035 ≤ 0.014121
  tail40 : probability μ 0.04 ≤ 0.010457
  gap_lo : 0 ≤ gap μ b
  gap_hi : gap μ b ≤ 0.004416
  total : initial μ + gap μ b ≤ 0.63281246
  excess : excessMass μ b ≤ 0.00059053
  later : (overflow μ b).real (Icc 0.20 1) / initial μ ≤ 0.00024125
  small : (cross μ).real (Ioo 0 0.02) / initial μ ≤ 5.70*variance μ
  absolute : (cross μ).real (Ioo 0 0.02) / initial μ ≤ 0.00007912

end Ruler170.Localization
