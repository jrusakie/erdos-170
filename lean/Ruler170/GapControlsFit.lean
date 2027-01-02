module

public import Ruler170.GapControls

/-! El ajuste del valor en cero cobra tres veces el error de aproximación en la rama negativa. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

open Stationary Stationary.Solution Enclose

namespace Curve

theorem Node.before (i : Node) {t : ℝ} (ht : t ≤ 0) :
    i.atRow centered t = i.atRow fixedD t := by
  cases i <;> simp only [Node.atRow,mid,centered_left _ ht]

variable {i : Node} {P : Piece}

theorem Matches.negative (w : Matches i P) {t : ℝ} (ht : t ∈ Icc (-0.16:ℝ) 0) :
    |i.atRow fixedD t - (pol P.n (-t) - pol P.n 0 + i.atRow fixedD 0)| ≤ 0.00000042 := by
  have a := w.back (t := -t) ⟨neg_nonneg.mpr ht.2, by linarith only [ht.1]⟩
  have b := w.back (t := 0) (by norm_num)
  rw [neg_neg] at a
  rw [neg_zero] at b
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp a,abs_le.mp b]

theorem Matches.law (w : Matches i P) : Accurate (i.atRow fixedD) P.law := by
  intro t ht
  rw [Piece.law,across,splice]
  split_ifs with h
  · exact (w.plus ⟨h,ht.2⟩).trans (by norm_num)
  have a := w.negative ⟨ht.1,le_of_not_ge h⟩
  have b := w.plus (t := 0) (by norm_num)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp a,abs_le.mp b]

theorem Matches.move (w : Matches i P) (q : Shape P) :
    ∀ x ∈ Icc (-0.16:ℝ) 0.271, |i.atRow centered x - P.move x| ≤ 0.000001 := by
  intro t ht
  rw [Piece.move,Pi.add_apply,across,splice]
  split_ifs with h
  · exact (w.front ⟨h,ht.2⟩).trans (by norm_num)
  have a := w.negative ⟨ht.1,le_of_not_ge h⟩
  have b := w.front (t := 0) (by norm_num)
  have l : (0:ℝ) ≤ b₀ := by norm_num [b₀]
  rw [i.before le_rfl,extra_zero q.matchH l] at b
  rw [i.before (le_of_not_ge h), extra_zero q.matchH ((le_of_not_ge h).trans l),abs_le]
  constructor <;> linarith only [abs_le.mp a,abs_le.mp b]

theorem Matches.curves (w : Matches i P) (q : Shape P) :
    Curves (i.atRow fixedD) (i.atRow centered) :=
  of_approx w.law (fun _ hx ↦ w.move q _ ⟨hx.1,by linarith only [hx.2]⟩) q.bend q.short

theorem Matches.long (w : Matches i P) (q : Shape P) :
    Long (i.atRow fixedR) 0.000005 := by
  have h : ∀ x, i.atRow centered x = i.atRow fixedR x + i.atRow (fun β _ ↦ offset (basis β)) 0 := by
    intro x
    cases i <;> simp only [Node.atRow,mid,centered]
    ring
  intro t ht s hs
  have B : t ≤ 0.161 := ht.2.trans (by norm_num [b₀])
  have E := w.move q
  have a := abs_le.mp (E s ⟨by linarith only [hs.1],by linarith only [hs.2]⟩)
  have b := abs_le.mp (E (-s) ⟨by linarith only [hs.2],by linarith only [hs.1]⟩)
  have c := abs_le.mp (E (s+t) ⟨by linarith only [hs.1,ht.1],by linarith only [hs.2,B]⟩)
  have d := abs_le.mp (E (-s+t) ⟨by linarith only [hs.2,ht.1],by linarith only [hs.1,B]⟩)
  rw [h] at a b c d
  linarith only [q.long t ht s hs,a.1,b.1,c.2,d.2]

end Curve

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.Curve.Matches.curves
#check @Gap.Curve.Matches.long
#print axioms Gap.Curve.Matches.curves
#print axioms Gap.Curve.Matches.long
