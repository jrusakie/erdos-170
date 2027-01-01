module

public import Ruler170.RawChain

/-! Escala entera común para la integral, las coordenadas y el cambio de tarifa. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace RawPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact

open RawPrice.Bundle

def turn := 245*B/1000
def enough (l r : ℕ) (upper : Bool) :=
  if upper then decide (turn ≤ l) else decide (r ≤ turn)

def spareRow (upper : Bool) : Vec :=
  if upper then [75384,-9000] else [1884,591000]

theorem spare_eq {l r : ℕ} {t : ℝ} {a : Bool} (e : enough l r a = true)
    (ht : t ∈ Icc (site l) (site r)) : Enclose.eval (spareRow a) t = 10^5 * spare t := by
  have E : site turn = 0.1225 := by norm_num [site,twice,turn,B]
  cases a
  · have H := ht.2.trans ((site_le.mpr (of_decide_eq_true e : r ≤ turn)).trans_eq E)
    rw [spare,rawRadius,min_eq_left (by linarith only [H])]
    norm_num [spareRow,Enclose.eval]
    ring
  have H := E.symm.trans_le ((site_le.mpr (of_decide_eq_true e : turn ≤ l)).trans ht.1)
  rw [spare,rawRadius,min_eq_right (by linarith only [H])]
  norm_num [spareRow,Enclose.eval]
  ring

def cash (s : Setup) (a : Bool) (x : Bundle) :=
  let q := literal (spareRow a)
  let u := literal (srow s.high)
  let v := literal (yrow s.high)
  int scaleN * (int meshN * (q*q + int (-1775000)) +
    int (-50000000*((B:ℤ)-knot)) * (u*u + int 250*(v*v))) +
    int (-275000000000*(meshN:ℤ))*x

theorem dx_eq : (meshN:ℝ) * dx = (B:ℝ)-knot := by
  norm_num [meshN,dx,b₀,B,knot]

theorem cash_eq {l r : ℕ} {t : ℝ} {a : Bool} (s : Setup) (e : enough l r a = true)
    (ht : t ∈ Icc (site l) (site r)) {x : Bundle}
    (h : (interp t).read x = scaleN * area (s.target t)) :
    (interp t).read (cash s a x) = scaleN * (meshN:ℝ) * 10^10 *
      (spare t ^ 2 - (25*(1.1 * area (s.target t) + 0.0000071) + fee (first s.high t) (last s.high t))) := by
  simp only [cash,Meaning.add,Meaning.mul,int_eq,literal_eq,spare_eq e ht,h,fee,first,last]
  push_cast
  rw [← dx_eq]
  ring

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.spare_eq
#check @RawPrice.dx_eq
#check @RawPrice.cash_eq
#print axioms RawPrice.spare_eq
#print axioms RawPrice.dx_eq
#print axioms RawPrice.cash_eq
