module

public import Ruler170.SmoothFlat

/-! Bandas comunes a los dos puntos que se restan, con traslaciones de ambos signos. -/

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

structure Data (u : Front) (q r : Spline.Data) (j k : Law.Trio) : Prop where
  knot : NearKnot u.b
  ends : Gap.Ends u
  start : |u.shape.val u.b| ≤ 0.034
  slopes : Law.Bounds j k
  first : Law.Fit (Law.flatLeft u) q j 14
  second : Law.Fit (Law.flatRight u) r k 10
  curve : Curves q r

def outer (x : ℝ) :=
  if x ≤ 0.21 then (10.1:ℝ) else if x ≤ 0.35 then 18 else if x ≤ 0.60 then 24 else 14.5

def inner (x : ℝ) :=
  if x ≤ 0.35 then (16:ℝ) else if x ≤ 0.90 then 11 else 0

def leftErr (u : Front) (j : Law.Trio) (x t z : ℝ) :=
  rem (Law.flatLeft u) j x z - rem (Law.flatLeft u) j (x-t) z

def rightErr (u : Front) (k : Law.Trio) (x t z : ℝ) :=
  rem (Law.flatRight u) k (x+t) z - rem (Law.flatRight u) k x z

variable {u : Front} {q r : Spline.Data} {j k : Law.Trio} (d : Data u q r j k)
    {t x z : ℝ} (ht : t ∈ Ioo (0:ℝ) u.b) (hx : x ∈ Icc (0.10:ℝ) 1.06) (hz : |z| ≤ 0.055)

include d in
theorem Data.top : u.b ≤ 0.1602 := d.knot.2.trans knot_box.2

include d ht hx hz

theorem Data.left_common {l a m n : ℝ} (f : Band q l a m n) (p : 0 ≤ m) (g : 0 ≤ n)
    (b : 0 ≤ l) (c : a ≤ 1.16) (L : l = 0 ∨ l ≤ x-t-|z|) (R : x+|z| ≤ a) :
    |leftErr u j x t z| ≤ (m+n)*z^2 + 8e-8 := by
  have E {y : ℝ} (hy : y ∈ Icc (x-t) x) : Within m n z (rem (Law.flatLeft u) j y z) := by
    rcases le_or_gt y 0.1 with h|h
    · rw [flat_o d.ends _ (by linarith only [hx.1,ht.2,hy.1,d.top]) h hz]
      exact Within.zero p g z
    refine f.bounds d.first b c ?_ (by linarith only [hy.2,R])
    rcases L with e|e
    · linarith only [h,hz,e]
    linarith only [hy.1,e]
  exact (E ⟨sub_le_self x ht.1.le,le_rfl⟩).gap (E ⟨le_rfl,sub_le_self x ht.1.le⟩)

omit hx in
theorem Data.right_common {l m n : ℝ} (f : Band r l 1.16 m n) (p : 0 ≤ m) (g : 0 ≤ n)
    (b : 0 ≤ l) (L : l ≤ x-|z|) :
    |rightErr u k x t z| ≤ (m+n)*z^2 + 8e-8 := by
  have E {y : ℝ} (hy : x ≤ y) : Within m n z (rem (Law.flatRight u) k y z) := by
    rcases le_or_gt 0.90 y with h|h
    · rw [flat_i d.ends d.top _ h hz]
      exact Within.zero p g z
    exact f.bounds d.second b le_rfl (by linarith only [hy,L]) (by linarith only [h,hz])
  exact (E (le_add_of_nonneg_right ht.1.le)).gap (E le_rfl)

theorem Data.bound_left : |leftErr u j x t z| ≤ outer x*z^2 + 8e-8 := by
  unfold outer
  split_ifs with a b c
  · have H := d.left_common ht hx hz d.curve.oa (by norm_num) (by norm_num) le_rfl
      (by norm_num) (Or.inl rfl) (by linarith only [a,hz])
    linarith only [H]
  · have H := d.left_common ht hx hz d.curve.ob (by norm_num) (by norm_num) le_rfl
      (by norm_num) (Or.inl rfl) (by linarith only [b,hz])
    linarith only [H]
  · have H := d.left_common ht hx hz d.curve.oc (by norm_num) (by norm_num) le_rfl
      le_rfl (Or.inl rfl) (by linarith only [c,hz])
    linarith only [H]
  have H := d.left_common ht hx hz d.curve.od (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (Or.inr (by linarith only [c,hz,ht.2,d.top])) (by linarith only [hx.2,hz])
  linarith only [H]

theorem Data.bound_right : |rightErr u k x t z| ≤ inner x*z^2 + 8e-8 := by
  unfold inner
  split_ifs with a c
  · have H := d.right_common (x := x) ht hz d.curve.ia (by norm_num) (by norm_num) le_rfl
      (by linarith only [hx.1,hz])
    linarith only [H]
  · have H := d.right_common (x := x) ht hz d.curve.ib (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [a,hz])
    linarith only [H]
  rw [rightErr,flat_i d.ends d.top k (y := x+t) (by linarith only [c,ht.1]) hz,
    flat_i d.ends d.top k (y := x) (by linarith only [c]) hz]
  norm_num

end Smooth

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Smooth.Data.bound_left
#check @Smooth.Data.bound_right
#print axioms Smooth.Data.bound_left
#print axioms Smooth.Data.bound_right
