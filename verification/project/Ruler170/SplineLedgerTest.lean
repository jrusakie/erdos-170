module

public import Ruler170.SplineLedger

/-! Certificados de ventana con reutilización de filas y cinco discos de Laplace. -/

@[expose] public section
open Real Set MeasureTheory
namespace Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Borel CosInt Ruler170.Harmonic.Laplace

open Ruler170.Harmonic Ruler170.Branches Ruler170.Branches.Trees.Even SparseRulers

open Ruler170.Harmonic.Laplace.Extra
namespace Ledger

structure Page where
  loans : List Loan
  ends : List Gate
  extra : Coeff

def check (T : List Entry) (z : Page) (w : Extra.Ticket) (P : List Slice) (r j v : ℤ)
    (A B : Track) (n : ℕ) :=
  accepts T z.loans && Fine.supplement w P r (v + cost z.loans) z.ends z.extra j
    (A.add (.line (pages z.loans))) (B.add nilTrack) n

def lowerTest (T : List Entry) (z : Page) (w : Extra.Ticket) (P : List Slice) (r j v : ℤ)
    (k n : ℕ) := check T z w P r j (100000000*v) (.line (stepCode k den)) nilTrack n

def upperTest (T : List Entry) (z : Page) (w : Extra.Ticket) (P : List Slice) (r j v : ℤ)
    (k l n : ℕ) :=
  check T z w P r j (-(100000000*v)) (.line (partCode k l (-(den:ℤ)))) nilTrack n

noncomputable section
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {P : List Slice} {r j v : ℤ}
    {w : Extra.Ticket} {T : List Entry} {z : Page} {k l n : ℕ}
    (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) (hL : LeftMass μ)
    (b : Book μ T) (h : ‖Q μ (point b4)‖ ≤ (r:ℝ)/10000)
    (hx : ‖Q μ (point b4x)‖ ≤ (j:ℝ)/10000) (d : Known μ P) (c : Present μ w.more)

include hf hc hL b h hx d c

theorem gain {A B : Track} {u : ℝ} (t : Twin μ A B u)
    (e : check T z w P r j v A B n = true) : (v:ℝ) < 10000*u := by
  rw [check,Bool.and_eq_true] at e
  have g := Fine.gain_extra hf hc hL (G := z.ends) (p := z.extra) h hx d c
    (t.add (b.charge (L := z.loans) e.1)) (v := v + cost z.loans) (n := n) e.2
  rw [Int.cast_add] at g
  linarith only [g]

theorem improve (a : k < 200) (e : lowerTest T z w P r j v k n = true) :
    Before μ k v := by
  have q := gain (z := z) hf hc hL b h hx d c (prefix_charge a den)
    (v := 100000000*v) (n := n) e
  unfold Before
  norm_num [den] at q
  linarith only [q]

theorem reduce (a : k < 200) (g : k ≤ l) (e : upperTest T z w P r j v k l n = true) :
    Inside μ k l v := by
  have q := gain (z := z) hf hc hL b h hx d c (part_charge a g (show -(den:ℤ) ≤ 0 by decide))
    (v := -(100000000*v)) (n := n) e
  unfold Inside
  norm_num [den] at q
  linarith only [q]

end
end Ledger
end Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Branches.Trees.Turn.Spline.Ledger
#check @improve
#check @reduce
#print axioms improve
#print axioms reduce
