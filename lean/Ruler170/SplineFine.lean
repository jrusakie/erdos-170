module

public import Ruler170.SplineEnds

/-! Suma del crédito por ventanas finas a un objetivo de localización. -/

@[expose] public section
open Real Set MeasureTheory
namespace Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Borel CosInt Ruler170.Harmonic.Laplace

open Ruler170.Harmonic Ruler170.Branches Ruler170.Branches.Trees.Even SparseRulers

open Ruler170.Harmonic.Laplace.Extra
namespace Fine

def check (w : Extra.Ticket) (P : List Slice) (r v : ℤ)
    (G : List Gate) (A B : Track) (n : ℕ) :=
  G.all valid && pays w P r (v - 10000*price G)
    (A.add (.line (pages G))) (B.add nilTrack) n

def lowerTest (w : Extra.Ticket) (P : List Slice) (r v : ℤ) (G : List Gate) (k n : ℕ) :=
  check w P r ((den:ℤ)*v) G (.line (stepCode k den)) nilTrack n

def upperTest (w : Extra.Ticket) (P : List Slice) (r v : ℤ) (G : List Gate) (k l n : ℕ) :=
  check w P r (-((den:ℤ)*v)) G (.line (partCode k l (-(den:ℤ)))) nilTrack n

noncomputable section
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {P : List Slice} {r v : ℤ}
    {w : Extra.Ticket} {G : List Gate} {k l n : ℕ} (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) (hL : LeftMass μ)

include hf hc hL

theorem gain {A B : Track} {u : ℝ} (h : ‖Q μ (point b4)‖ ≤ (r:ℝ)/10000)
    (d : Known μ P) (c : Present μ w.more) (p : Twin μ A B u)
    (e : check w P r v G A B n = true) : (v:ℝ) < 10000*u := by
  rw [check,Bool.and_eq_true] at e
  have b := Spline.gain hf hc hL h d c (p.add (charge hf e.1)) e.2
  push_cast at b
  linarith only [b]

theorem improve (h : ‖Q μ (point b4)‖ ≤ (r:ℝ)/10000)
    (d : Known μ P) (c : Present μ w.more) (b : k < 200)
    (e : lowerTest w P r v G k n = true) : Over μ k v := by
  have q := gain hf hc hL (G := G) h d c (prefix_charge b den) (v := (den:ℤ)*v) (n := n) e
  rw [Int.cast_mul] at q
  exact lt_of_mul_lt_mul_left (by linarith only [q] :
    ((den:ℤ):ℝ)*v < ((den:ℤ):ℝ)*(10000*μ.real (Ico 0 (tick k)))) (by positivity)

theorem reduce (h : ‖Q μ (point b4)‖ ≤ (r:ℝ)/10000)
    (d : Known μ P) (c : Present μ w.more) (b : k < 200) (a : k ≤ l)
    (e : upperTest w P r v G k l n = true) : Below μ k l v := by
  have q := gain hf hc hL (G := G) h d c (part_charge b a (show -(den:ℤ) ≤ 0 by decide))
    (v := -((den:ℤ)*v)) (n := n) e
  rw [Int.cast_neg,Int.cast_mul,Int.cast_neg] at q
  exact lt_of_mul_lt_mul_left (by linarith only [q] :
    ((den:ℤ):ℝ)*(10000*μ.real (Icc (tick k) (tick l))) < ((den:ℤ):ℝ)*v) (by positivity)

end
end Fine
end Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Branches.Trees.Turn.Spline
#check @Fine.improve
#check @Fine.reduce
#print axioms Fine.gain
#print axioms Fine.improve
#print axioms Fine.reduce
