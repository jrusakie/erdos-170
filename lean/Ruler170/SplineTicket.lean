module

public import Ruler170.SplineRadius

/-! Mejora de masa a partir del umbral ya demostrado y de una sola fila. -/

@[expose] public section
open Real Set MeasureTheory
namespace Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Borel CosInt Ruler170.Harmonic.Laplace

open Ruler170.Harmonic Ruler170.Branches Ruler170.Branches.Trees.Even SparseRulers

open Ruler170.Harmonic.Laplace.Extra

def proof (w : Extra.Ticket) (P : List Slice) (r v : ℤ) (n : ℕ) :=
  decide (rateCost w.tax r + max w.tax.w 0 * v + min w.tax.w 0 * 5500
    < 10000 * (w.gross + rebate w.more)) &&
  Extra.valid w.more &&
  issue w.core P w.gross ((four w.tax).add (moreA w.more)) (nilTrack.add (moreB w.more)) n

noncomputable section

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {P : List Slice}
  (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) (hL : LeftMass μ)

include hf hc hL

theorem raise {r v : ℤ} {n : ℕ} {w : Extra.Ticket}
    (h : ‖Q μ (point b4)‖ ≤ (r:ℝ)/10000)
    (l : Known μ P) (c : Present μ w.more) (e : proof w P r v n = true) : Above μ v := by
  rw [proof,Bool.and_eq_true,Bool.and_eq_true] at e
  have j := (four_cost hf hc hL w.tax h).add (collected hf hc c e.1.2)
  have pay := Twin.charge hf hc l j e.2
  have z : (rateCost w.tax r:ℝ) + max (w.tax.w:ℝ) 0 * v + min (w.tax.w:ℝ) 0 * 5500 <
      10000*((w.gross:ℝ)+rebate w.more) := by
    exact_mod_cast (of_decide_eq_true e.1.1)
  by_contra op
  have f : 10000 * μ.real (Ico 0 0.1) ≤ v := le_of_not_gt op
  rcases le_total 0 (w.tax.w:ℝ) with p|p
  · rw [max_eq_left p,min_eq_right p] at z
    linarith only [pay,z,mul_le_mul_of_nonneg_left f p]
  rw [max_eq_right p,min_eq_left p] at z
  linarith only [pay,z,mul_le_mul_of_nonpos_left (first_raise hf hc hL).le p]

end
end Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Branches.Trees.Turn.Spline
#check @Ruler170.Branches.Trees.Turn.Spline.raise
#print axioms Ruler170.Branches.Trees.Turn.Spline.raise
