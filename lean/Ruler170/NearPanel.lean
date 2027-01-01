module

public import Ruler170.NearChain

/-! Dos cotas superiores y una aproximación bilateral del término lineal. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace NearPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact

open RawPrice


open Jets RawPrice.Bundle

def AtMost (s : Setup) (j : Kind) (a : ℤ) (l r : ℕ) :=
  ∀ t ∈ Icc (site l) (site r), IntegrableOn (fun x ↦ density s t x j) window ∧
    areaAt s j t ≤ (a:ℝ) / 1000

def LineFit (s : Setup) (l r : ℕ) :=
  ∀ t ∈ Icc (site l) (site r), IntegrableOn (fun x ↦ density s t x .axis) window ∧
    |areaAt s .axis t - fit s.high t| ≤ 0.0012

def remain (a : ℤ) (d : Bundle) := int (a * units) + int (-1000)*d
def delta (h : Bool) (d : Bundle) := int (10^6)*d + int (-units)*literal (cubic h)

variable {s : Setup} {l m r : ℕ} {a : ℤ} {j : Kind}

theorem certify_top (ps : Cells) (p : Vec) (lt : l < r)
    (e : links s j l r lowerEdge ps = true)
    (eq : (remain a (allCells s j lowerEdge ps)).test p = true)
    (z : good (transform l r p).2 = true) : AtMost s j a l r := by
  intro t ht
  obtain ⟨J,E⟩ := sum_area e ht
  have H := transformed lt z ht
  rw [← Bundle.agree eq t,remain,Meaning.add,Meaning.mul,int_eq,int_eq,E,Int.cast_mul] at H
  refine ⟨J,le_of_mul_le_mul_left ?_ units_pos⟩
  norm_num only [Int.cast_neg,Int.cast_ofNat] at H
  linarith only [H]

theorem certify_line (ps : Cells) (p : Vec)
    (e : links s .axis l r lowerEdge ps = true)
    (eq : (delta s.high (allCells s .axis lowerEdge ps)).test p = true)
    (z : fixedCheck l r p (1200*units) = true) : LineFit s l r := by
  intro t ht
  obtain ⟨J,E⟩ := sum_area e ht
  have H := fixedCheck.correct z ht
  rw [← Bundle.agree eq t,delta,Meaning.add,Meaning.mul,Meaning.mul,int_eq,int_eq,E,literal_eq,
    Int.cast_neg,Int.cast_mul] at H
  norm_num [abs_le] at H
  refine ⟨J,?_⟩
  rw [fit,abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ units_pos <;> linarith only [H.1,H.2]

theorem AtMost.join (x : AtMost s j a l m) (y : AtMost s j a m r) :
    AtMost s j a l r := by
  intro t ht
  rcases le_total t (site m) with h|h
  · exact x t ⟨ht.1,h⟩
  exact y t ⟨h,ht.2⟩

theorem LineFit.join (x : LineFit s l m) (y : LineFit s m r) :
    LineFit s l r := by
  intro t ht
  rcases le_total t (site m) with h|h
  · exact x t ⟨ht.1,h⟩
  exact y t ⟨h,ht.2⟩

end NearPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @NearPrice.certify_top
#check @NearPrice.certify_line
#check @NearPrice.AtMost.join
#check @NearPrice.LineFit.join
#print axioms NearPrice.certify_top
#print axioms NearPrice.certify_line
#print axioms NearPrice.AtMost.join
#print axioms NearPrice.LineFit.join
