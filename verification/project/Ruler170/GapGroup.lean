module

public import Ruler170.GapTrackBound

/-! Agrupar por nudo antes de combinar las tres evaluaciones del control central. -/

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

open Exact.Short Jets

theorem val_collect (U : Track) (t : ℝ) : valAt U.collect t = valAt U t :=
  Jets.read_gather _ _

def compactCombo (r s : ℤ) (U V P Q : Train) : Track :=
  let mixT := fun u v ↦ ((Track.start u).times (Track.start v)).collect
  (((timesInt (10^40) (mixT U P)).plus (timesInt (s*10^33) (mixT U Q))).plus
    (timesInt (r*10^33) (mixT V P))).plus (timesInt (r*s*10^26) (mixT V Q))

theorem compact_eq (r s : ℤ) (U V P Q : Train) (t : ℝ) :
    valAt (compactCombo r s U V P Q) t = valAt (combo r s U V P Q) t := by
  simp only [compactCombo,combo,val_plus,val_times,val_collect]

def compactTail (n : ℤ) :=
  let a := 100*tipZ n*tipZ n
  let c := 100*tipZ n*invZ n
  (((timesInt a rampT).plus (timesInt (-a) (antiT hPos vPos).collect)).plus
    (timesInt c (antiT hPos yPos).collect)).plus (timesInt (-c) (antiT pPos vPos).collect)

theorem compact_tail (n : ℤ) (t : ℝ) :
    valAt (compactTail n) t = valAt (tailT n) t := by
  simp only [compactTail,tailT,val_plus,val_times,val_collect]

def groupD (n : ℤ) := compactCombo (-n) n vNeg yNeg hPos pPos
def groupN (n : ℤ) := (compactCombo n (-n) hNeg pNeg vPos yPos).plus (compactTail n)
def groupR (n : ℤ) : Track :=
  ((groupD n).plus (timesInt (10^21 * beginZ n * Jets.S) (leading hPos))).plus
    (timesInt (10^14 * beginZ n * n * Jets.S) (leading pPos))

theorem groupD_eq (n : ℤ) (t : ℝ) : valAt (groupD n) t = valAt (leadD n) t :=
  compact_eq ..

theorem groupR_eq (n : ℤ) (t : ℝ) : valAt (groupR n) t = valAt (leadR n) t := by
  simp only [groupR,leadR,val_plus,groupD_eq]

theorem groupN_eq (n : ℤ) (t : ℝ) : valAt (groupN n) t = valAt (fullN n) t := by
  simp only [groupN,fullN,leadN,val_plus,compact_eq,compact_tail]

theorem regroup {i : Node} {p q : List ℤ} {n : ℕ} {u v : ℤ → Track}
    (e : ∀ a t, valAt (u a) t = valAt (v a) t)
    (w : BoundsOn (residue i u p q) n) : BoundsOn (residue i v p q) n := by
  intro t ht
  have E := w t ht
  cases i <;> simp only [residue,Node.merge,val_plus,val_times,e] at E ⊢ <;> exact E

end Curve

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.Curve.groupN_eq
#check @Gap.Curve.regroup
#print axioms Gap.Curve.groupN_eq
#print axioms Gap.Curve.regroup
