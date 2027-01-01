module

public import Ruler170.FourierWing

/-! Propagación de recintos en las dos transformadas. -/

@[expose] public section
open Real MeasureTheory Set
namespace Ruler170.Harmonic.Laplace
open Ruler170.Borel Ruler170.Branches Ruler170.Branches.Trees Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Even Ruler170.Branches.Trees.CosInt SparseRulers

namespace Secants
open Spline

open Extra Ledger

structure Roll where
  cuts : List Quote
  ends : List Wing

def audit (R : List Rect) (o : Roll) (H : List Coupling.Support) (L : List Coupling.Link)
    (T : List Entry) (z : Page) (w : Extra.Ticket) (P : List Slice) (r j v : ℤ)
    (A B : Track) (n : ℕ) :=
  o.cuts.all (Quote.test R) && o.ends.all Wing.ok &&
  Coupling.audit H L T z w P r j (v + price o.cuts)
    ((A.add (primary o.cuts)).add (.line (wings o.ends))) ((B.add (secondary o.cuts)).add nilTrack) n

def test (R : List Rect) (o : Roll) (H : List Coupling.Support) (L : List Coupling.Link)
    (T : List Entry) (z : Page) (w : Extra.Ticket) (P : List Slice) (r j : ℤ)
    (p : Sight) (n : ℕ) :=
  decide (p.k ≤ 40) && audit R o H L T z w P r j (10^12*p.l) p.line nilTrack n

def facet (R : List Rect) (o : Roll) (H : List Coupling.Support) (L : List Coupling.Link)
    (T : List Entry) (z : Page) (w : Extra.Ticket) (P : List Slice) (r j : ℤ)
    (p : Coupling.Facet) (n : ℕ) :=
  audit R o H L T z w P r j (10^12*p.level) p.line nilTrack n

def exclude (R : List Rect) (o : Roll) (H : List Coupling.Support) (L : List Coupling.Link)
    (T : List Entry) (z : Page) (w : Extra.Ticket) (P : List Slice) (r j : ℤ) (n : ℕ) :=
  audit R o H L T z w P r j 0 nilTrack nilTrack n

def upperTest (R : List Rect) (o : Roll) (H : List Coupling.Support) (L : List Coupling.Link)
    (T : List Entry) (z : Page) (w : Extra.Ticket) (P : List Slice) (r j v : ℤ) (k l n : ℕ) :=
  audit R o H L T z w P r j (-(100000000*v)) (.line (partCode k l (-(den:ℤ)))) nilTrack n

def lowerTest (R : List Rect) (o : Roll) (H : List Coupling.Support) (L : List Coupling.Link)
    (T : List Entry) (z : Page) (w : Extra.Ticket) (P : List Slice) (r j v : ℤ) (k n : ℕ) :=
  audit R o H L T z w P r j (100000000*v) (.line (stepCode k den)) nilTrack n

noncomputable section
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {P : List Slice} {r j v : ℤ}
    {w : Extra.Ticket} {T : List Entry} {z : Page} {k l n : ℕ}
    {H : List Coupling.Support} {L : List Coupling.Link} {R : List Rect} {o : Roll}
    (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) (hL : LeftMass μ)
    (b : Book μ T) (h : ‖Q μ (point b4)‖ ≤ (r:ℝ)/10000)
    (hx : ‖Q μ (point b4x)‖ ≤ (j:ℝ)/10000) (d : Known μ P) (c : Present μ w.more)
    (rd : Coupling.Ready μ H) (a : Holds μ R)

include hf hc hL b h hx d c rd a

theorem gain {A B : Track} {u : ℝ} (t : Twin μ A B u)
    (e : audit R o H L T z w P r j v A B n = true) : (v:ℝ) < 10000*u := by
  simp only [audit,Bool.and_eq_true] at e
  have g := Coupling.gain (z := z) (L := L) hf hc hL b h hx d c rd
    ((t.add (paid hf a (L := o.cuts) e.1.1)).add (free hf hc (W := o.ends) e.1.2))
    (v := v + price o.cuts) (n := n) e.2
  rw [Int.cast_add] at g
  linarith only [g]

theorem see {p : Sight} (e : test R o H L T z w P r j p n = true) : p.Holds μ := by
  rw [test,Bool.and_eq_true,decide_eq_true_eq] at e
  have g := gain (z := z) (L := L) (o := o) hf hc hL b h hx d c rd a (sight_paid p e.1)
    (v := 10^12*p.l) (n := n) e.2
  unfold Sight.Holds
  norm_num [den] at g
  linarith only [g]

theorem face {f : Coupling.Facet} (e : facet R o H L T z w P r j f n = true) :
    f.Holds μ := by
  have g := gain (z := z) (L := L) (o := o) hf hc hL b h hx d c rd a (f.testimony hf)
    (v := 10^12*f.level) (n := n) e
  unfold Coupling.Facet.Holds
  push_cast at g
  linarith only [g]

theorem reject (e : exclude R o H L T z w P r j n = true) : False := by
  have g := gain (z := z) (L := L) (o := o) hf hc hL b h hx d c rd a Twin.zero
    (v := 0) (n := n) e
  norm_num at g

theorem improve (m : k < 200) (e : lowerTest R o H L T z w P r j v k n = true) :
    Before μ k v := by
  have q := gain (z := z) (L := L) (o := o) hf hc hL b h hx d c rd a (prefix_charge m den)
    (v := 100000000*v) (n := n) e
  unfold Before
  norm_num [den] at q
  linarith only [q]

theorem reduce (m : k < 200) (g : k ≤ l) (e : upperTest R o H L T z w P r j v k l n = true) :
    Inside μ k l v := by
  have q := gain (z := z) (L := L) (o := o) hf hc hL b h hx d c rd a
    (part_charge m g (show -(den:ℤ) ≤ 0 by decide)) (v := -(100000000*v)) (n := n) e
  unfold Inside
  norm_num [den] at q
  linarith only [q]

end

end Secants
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace.Secants
#check @see
#check @reject
#print axioms see
#print axioms reject
#print axioms face
#print axioms improve
#print axioms reduce
