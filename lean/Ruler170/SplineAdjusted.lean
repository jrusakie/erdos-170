module

public import Ruler170.LaplaceAdjusted
public import Ruler170.SplineCap35

/-! Añadir la frecuencia ajustada con su propio precio a las cuatro anteriores. -/

@[expose] public section
open Real Set MeasureTheory
namespace Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Borel CosInt Ruler170.Harmonic.Laplace

open Ruler170.Harmonic Ruler170.Branches Ruler170.Branches.Trees.Even SparseRulers

open Ruler170.Harmonic.Laplace.Extra
namespace Fine

def supplement (w : Extra.Ticket) (P : List Slice) (r v : ℤ)
    (G : List Gate) (p : Coeff) (j : ℤ) (A B : Track) (n : ℕ) :=
  check w P r (v + Spline.price p * j) G (A.add (disc b4x data4x p)) (B.add nilTrack) n

noncomputable section
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {P : List Slice} {r v j : ℤ}
    {w : Extra.Ticket} {G : List Gate} {n : ℕ} (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) (hL : LeftMass μ)

include hf in
theorem adjusted_cost (p : Coeff) (h : ‖Q μ (point b4x)‖ ≤ (j:ℝ)/10000) :
    Twin μ (disc b4x data4x p) nilTrack ((Spline.price p:ℝ)*(j/10000:ℝ)) := by
  obtain ⟨F,u,a⟩ := disc_cost (μ := μ) (mem_ae_iff.mpr hf.1)
    Laplace.ok4x (Laplace.valid Laplace.ok4x data4x_ok) p h
  exact Twin.on_left (f := F) u a

include hf hc hL in
theorem gain_extra {A B : Track} {u : ℝ} {p : Coeff}
    (h : ‖Q μ (point b4)‖ ≤ (r:ℝ)/10000) (hx : ‖Q μ (point b4x)‖ ≤ (j:ℝ)/10000)
    (d : Known μ P) (c : Present μ w.more) (t : Twin μ A B u)
    (e : supplement w P r v G p j A B n = true) : (v:ℝ) < 10000*u := by
  have b := gain hf hc hL (G := G) h d c (t.add (adjusted_cost hf p hx))
    (v := v + Spline.price p * j) (n := n) e
  push_cast at b
  linarith only [b]

end
end Fine
end Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Branches.Trees.Turn.Spline
#check @Fine.gain_extra
#print axioms Fine.adjusted_cost
#print axioms Fine.gain_extra
