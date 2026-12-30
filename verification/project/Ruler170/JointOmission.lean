module

public import Ruler170.JointJet
public import Ruler170.JointResult

/-! Cierre de las dos cotas de proyección para el plan y las tablas fijados. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


open IntegerAxes

theorem top_fits : (fullJet top_phi top_eta).Fits 0.00382 := by
  refine fits_joint (d := 9.88) (by norm_num) regular_top ?_
  have h : 9.88 + (fullJet top_phi top_eta).height ≤ 17.842356 := by
    linarith only [fullJet_height top_phi top_eta]
  exact h.trans (by norm_num)

theorem bottom_fits : (fullJet bottom_phi bottom_eta).Fits 0.00382 := by
  refine fits_joint (d := 10.86) (by norm_num) regular_bottom ?_
  have h : 10.86 + (fullJet bottom_phi bottom_eta).height ≤ 17.741224 := by
    linarith only [fullJet_height bottom_phi bottom_eta]
  exact h.trans (by norm_num)

theorem chosen_bounds : ∀ r ∈ Second, ((plan chosenTable).kernel 0.6219 r).operator.Bound 0.00382 := by
  intro r hr
  rcases (show r = -0.0048 ∨ r = 0.0071 from hr) with e|e
  · rw [e,show (-0.0048:ℝ) = ((-48:ℤ):ℝ)/10000 by norm_num]
    exact (fullJet bottom_phi bottom_eta).omitted bottom_fits
  rw [e,show (0.0071:ℝ) = ((71:ℤ):ℝ)/10000 by norm_num]
  exact (fullJet top_phi top_eta).omitted top_fits

end
end Ruler170.Wirtinger.Trace.Panels

namespace Erdos170
open Ruler170 Ruler170.Wirtinger.Trace Ruler170.Wirtinger.Trace.IntegerAxes
open Ruler170.Localization.Drift Ruler170.Exact Ruler170.PolynomialTrial Ruler170.Shares

theorem erdos170.panel_lower (l : Localize)
    (test : ∀ r ∈ Second, UpperTest ((plan chosenTable).sign 0.6219 r))
    (f : Affine.ValueFamilies chosen) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) :=
  erdos170.seven_lower l (erdos170.compare_joint test Panels.chosen_bounds f)

theorem erdos170.panel_value (l : Localize)
    (test : ∀ r ∈ Second, UpperTest ((plan chosenTable).sign 0.6219 r))
    (f : Affine.ValueFamilies chosen) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.value_from_lower (erdos170.panel_lower l test f)

end Erdos170

open Erdos170 Ruler170.Wirtinger.Trace.Panels
#check @chosen_bounds
#check @erdos170.panel_lower
#check @erdos170.panel_value
#print axioms top_fits
#print axioms bottom_fits
#print axioms chosen_bounds
#print axioms erdos170.panel_lower
#print axioms erdos170.panel_value
