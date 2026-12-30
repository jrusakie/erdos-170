module

public import Ruler170.SmoothLow
public import Ruler170.SmoothHigh

/-! De las bandas verificadas a la oscilación de dos segundas diferencias. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Smooth
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

def Band (d : Spline.Data) (l r m n : ℝ) :=
  ∀ y ∈ Ioo l r, -Spline.bend d y ≤ m ∧ Spline.bend d y ≤ n

theorem bandOf {d : Spline.Data} {g : List Spline.Zone} (h : Spline.Bounded d g)
    {l r : ℕ} {m n : ℤ} (e : band l r m n ∈ g) :
    Band d (l/100-0.05) (r/100+0.05) ((m:ℝ)*1000/10^4) ((n:ℝ)*1000/10^4) := by
  intro y hy
  have K : Spline.localTest (band l r m n) y := by
    simpa only [Spline.localTest,Spline.start_eq,band] using hy
  simpa [band,Spline.line] using h _ e y K

structure Curves (q r : Spline.Data) : Prop where
  oa : Band q 0 0.27 0.1 10
  ob : Band q 0 0.41 8 10
  oc : Band q 0 1.16 14 10
  od : Band q 0.38 1.12 14 0.5
  ia : Band r 0 1.16 10 6
  ib : Band r 0.29 1.16 10 1

theorem curves {q r : Spline.Data} (h : Spline.Bounded q rowO) (k : Spline.Bounded r rowI) :
    Curves q r := by
  constructor
  · convert bandOf h (show band 5 22 1 100 ∈ rowO by simp [rowO]) using 1 <;> norm_num
  · convert bandOf h (show band 5 36 80 100 ∈ rowO by simp [rowO]) using 1 <;> norm_num
  · convert bandOf h (show band 5 111 140 100 ∈ rowO by simp [rowO]) using 1 <;> norm_num
  · convert bandOf h (show band 43 107 140 5 ∈ rowO by simp [rowO]) using 1 <;> norm_num
  · convert bandOf k (show band 5 111 100 60 ∈ rowI by simp [rowI]) using 1 <;> norm_num
  convert bandOf k (show band 34 111 100 10 ∈ rowI by simp [rowI]) using 1 <;> norm_num

def Within (m n z d : ℝ) := -m*z^2-4e-8 ≤ d ∧ d ≤ n*z^2+4e-8

theorem Within.zero {m n : ℝ} (p : 0 ≤ m) (q : 0 ≤ n) (z : ℝ) : Within m n z 0 :=
  ⟨by linarith only [mul_nonneg p (sq_nonneg z)],by linarith only [mul_nonneg q (sq_nonneg z)]⟩

theorem Within.gap {m n z d e : ℝ} (a : Within m n z d) (b : Within m n z e) :
    |d-e| ≤ (m+n)*z^2 + 8e-8 := by
  rw [abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

theorem Band.bounds {f : Test} {q : Spline.Data} {j : Law.Trio} {M : ℤ}
    {l r m n : ℝ} (a : Band q l r m n) (e : Law.Fit f q j M)
    {x z : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1.16) (L : l ≤ x-|z|) (R : x+|z| ≤ r) :
    Within m n z (rem f j x z) := by
  have E {y : ℝ} (hy : y ∈ Ioo (x-|z|) (x+|z|)) :=
    a y ⟨L.trans_lt hy.1,hy.2.trans_le R⟩
  have A := Spline.signed_second q (σ := -1) (c := m) (m := 0) (z := z) (x := x)
    (fun y hy _ ↦ by simpa only [neg_one_mul,zero_mul,add_zero] using (E hy).1)
  have D := Spline.signed_second q (σ := 1) (c := n) (m := 0) (z := z) (x := x)
    (fun y hy _ ↦ by simpa only [one_mul,zero_mul,add_zero] using (E hy).2)
  have F {y : ℝ} (h : y ∈ Icc (x-|z|) (x+|z|)) :=
    abs_le.mp (e.close y ⟨hl.trans (L.trans h.1),h.2.trans (R.trans hr)⟩)
  have U := F (y := x+z) ⟨by linarith only [neg_le_abs z],by linarith only [le_abs_self z]⟩
  have V := F (y := x-z) ⟨by linarith only [le_abs_self z],by linarith only [neg_le_abs z]⟩
  have W := F (y := x) ⟨by linarith only [abs_nonneg z],by linarith only [abs_nonneg z]⟩
  unfold Law.model at U V W
  unfold Shift.second at A D
  unfold rem Shift.second
  constructor <;> linarith only [A,D,U,V,W]

end Smooth

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Smooth.curves
#check @Smooth.Band.bounds
#check @Smooth.Within.gap
#print axioms Smooth.curves
#print axioms Smooth.Band.bounds
#print axioms Smooth.Within.gap
