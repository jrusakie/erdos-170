module

public import Ruler170.LaplaceRectangle

/-! Criterio para filas acopladas con cotas locales ya demostradas. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set

namespace Ruler170.Harmonic.Laplace
open SparseRulers Ruler170.Branches.Trees.RootArc

namespace Coupling

open Ruler170.Borel Ruler170.Branches.Trees.Turn Spline

open Ruler170.Branches Ruler170.Harmonic.Laplace.Extra
open Ruler170.Branches.Trees.Even
open Ledger

def audit (H : List Support) (L : List Link) (T : List Entry) (z : Page) (w : Extra.Ticket)
    (P : List Slice) (r j v : ℤ) (A B : Track) (n : ℕ) :=
  permitted H L && Ledger.check T z w P r j (v + total L) (A.add (first L)) (B.add (second L)) n

def faceTest (H : List Support) (L : List Link) (T : List Entry) (z : Page) (w : Extra.Ticket)
    (P : List Slice) (r j : ℤ) (f : Facet) (n : ℕ) :=
  audit H L T z w P r j (10^12*f.level) f.line nilTrack n

def exclude (H : List Support) (L : List Link) (T : List Entry) (z : Page) (w : Extra.Ticket)
    (P : List Slice) (r j : ℤ) (n : ℕ) :=
  audit H L T z w P r j 0 nilTrack nilTrack n

def upperTest (H : List Support) (L : List Link) (T : List Entry) (z : Page) (w : Extra.Ticket)
    (P : List Slice) (r j v : ℤ) (k l n : ℕ) :=
  audit H L T z w P r j (-(100000000*v)) (.line (partCode k l (-(den:ℤ)))) nilTrack n

def lowerTest (H : List Support) (L : List Link) (T : List Entry) (z : Page) (w : Extra.Ticket)
    (P : List Slice) (r j v : ℤ) (k n : ℕ) :=
  audit H L T z w P r j (100000000*v) (.line (stepCode k den)) nilTrack n

noncomputable section
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {P : List Slice} {r j v : ℤ}
    {w : Extra.Ticket} {T : List Entry} {z : Page} {k l n : ℕ}
    {H : List Support} {L : List Link} (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) (hL : LeftMass μ)
    (b : Book μ T) (h : ‖Q μ (point b4)‖ ≤ (r:ℝ)/10000)
    (hx : ‖Q μ (point b4x)‖ ≤ (j:ℝ)/10000) (d : Known μ P) (c : Present μ w.more)
    (rd : Ready μ H)

include hf hc hL b h hx d c rd

theorem gain {A B : Track} {u : ℝ} (t : Twin μ A B u)
    (e : audit H L T z w P r j v A B n = true) : (v:ℝ) < 10000*u := by
  rw [audit,Bool.and_eq_true] at e
  have g := Ledger.gain (z := z) hf hc hL b h hx d c
    (t.add (Ready.pay hf hc rd (L := L) e.1)) (v := v + total L) (n := n) e.2
  rw [Int.cast_add] at g
  linarith only [g]

theorem face {f : Facet} (e : faceTest H L T z w P r j f n = true) : f.Holds μ := by
  have g := gain (z := z) (L := L) hf hc hL b h hx d c rd (f.testimony hf)
    (v := 10^12*f.level) (n := n) e
  unfold Facet.Holds
  push_cast at g
  linarith only [g]

theorem reject (e : exclude H L T z w P r j n = true) : False := by
  have g := gain (z := z) (L := L) hf hc hL b h hx d c rd Twin.zero
    (v := 0) (n := n) e
  norm_num at g

theorem improve (a : k < 200) (e : lowerTest H L T z w P r j v k n = true) :
    Before μ k v := by
  have q := gain (z := z) (L := L) hf hc hL b h hx d c rd (prefix_charge a den)
    (v := 100000000*v) (n := n) e
  unfold Before
  norm_num [den] at q
  linarith only [q]

theorem reduce (a : k < 200) (g : k ≤ l) (e : upperTest H L T z w P r j v k l n = true) :
    Inside μ k l v := by
  have q := gain (z := z) (L := L) hf hc hL b h hx d c rd
    (part_charge a g (show -(den:ℤ) ≤ 0 by decide)) (v := -(100000000*v)) (n := n) e
  unfold Inside
  norm_num [den] at q
  linarith only [q]

end

end Coupling
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace.Coupling
#check @face
#check @reject
#print axioms face
#print axioms reject
#print axioms improve
#print axioms reduce
