module

public import Ruler170.SplineWindows

/-! Nuevos objetivos de localización bajo el umbral de masa ya probado. -/

@[expose] public section
open Real Set MeasureTheory
namespace Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Borel CosInt Ruler170.Harmonic.Laplace

open Ruler170.Harmonic Ruler170.Branches Ruler170.Branches.Trees.Even SparseRulers

open Ruler170.Harmonic.Laplace.Extra

def pays (w : Extra.Ticket) (P : List Slice) (r v : ℤ) (A B : Track) (n : ℕ) :=
  decide (w.tax.w ≤ 0 ∧ rateCost w.tax r + w.tax.w*5800 + v <
      10000*(w.gross + rebate w.more)) &&
  Extra.valid w.more &&
  issue w.core P w.gross (((four w.tax).add (moreA w.more)).add A)
    ((nilTrack.add (moreB w.more)).add B) n

def lowerTest (w : Extra.Ticket) (P : List Slice) (r v : ℤ) (k n : ℕ) :=
  pays w P r ((den:ℤ)*v) (.line (stepCode k den)) nilTrack n

def upperTest (w : Extra.Ticket) (P : List Slice) (r v : ℤ) (k l n : ℕ) :=
  pays w P r (-((den:ℤ)*v)) (.line (partCode k l (-(den:ℤ)))) nilTrack n

noncomputable section

def Over (μ : Measure ℝ) (k : ℕ) (v : ℤ) : Prop :=
  (v:ℝ) < 10000*μ.real (Ico 0 (tick k))

def Below (μ : Measure ℝ) (k l : ℕ) (v : ℤ) : Prop :=
  10000*μ.real (Icc (tick k) (tick l)) < (v:ℝ)

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {P : List Slice} {r v : ℤ}
    {w : Extra.Ticket} {k l n : ℕ} (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    (hL : LeftMass μ)

include hf hc hL

theorem gain {A B : Track} {u : ℝ} (h : ‖Q μ (point b4)‖ ≤ (r:ℝ)/10000)
    (d : Known μ P) (c : Present μ w.more) (p : Twin μ A B u)
    (e : pays w P r v A B n = true) : (v:ℝ) < 10000*u := by
  rw [pays,Bool.and_eq_true,Bool.and_eq_true] at e
  have t := ((four_cost hf hc hL w.tax h).add (collected hf hc c e.1.2)).add p
  have q := Twin.charge hf hc d t e.2
  obtain ⟨neg,budget⟩ := of_decide_eq_true e.1.1
  have a : (w.tax.w:ℝ) ≤ 0 := by exact_mod_cast neg
  have z : (rateCost w.tax r:ℝ) + (w.tax.w:ℝ)*5800 + v <
      10000*((w.gross:ℝ)+rebate w.more) := by exact_mod_cast budget
  linarith only [q,z,mul_le_mul_of_nonpos_left (second_raise hf hc hL).le a]

theorem improve (h : ‖Q μ (point b4)‖ ≤ (r:ℝ)/10000)
    (d : Known μ P) (c : Present μ w.more) (b : k < 200)
    (e : lowerTest w P r v k n = true) : Over μ k v := by
  have q := gain hf hc hL h d c (prefix_charge b den) (v := (den:ℤ)*v) (n := n) e
  rw [Int.cast_mul] at q
  exact lt_of_mul_lt_mul_left (by linarith only [q] :
    ((den:ℤ):ℝ)*v < ((den:ℤ):ℝ)*(10000*μ.real (Ico 0 (tick k)))) (by positivity)

theorem reduce (h : ‖Q μ (point b4)‖ ≤ (r:ℝ)/10000)
    (d : Known μ P) (c : Present μ w.more) (b : k < 200) (a : k ≤ l)
    (e : upperTest w P r v k l n = true) : Below μ k l v := by
  have q := gain hf hc hL h d c (part_charge b a (show -(den:ℤ) ≤ 0 by decide))
    (v := -((den:ℤ)*v)) (n := n) e
  rw [Int.cast_neg,Int.cast_mul,Int.cast_neg] at q
  exact lt_of_mul_lt_mul_left (by linarith only [q] :
    ((den:ℤ):ℝ)*(10000*μ.real (Icc (tick k) (tick l))) < ((den:ℤ):ℝ)*v) (by positivity)

end
end Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Branches.Trees.Turn.Spline
#check @gain
#check @improve
#check @reduce
#print axioms gain
#print axioms improve
#print axioms reduce
