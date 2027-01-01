module

public import Ruler170.SmoothPeel

/-! Separación de los tres vértices del resto regular de ambos perfiles. -/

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

theorem hinge (c x z : ℝ) : Shift.second (Polygon.hinge c) x z = tent c z x := by
  rw [← Wide.Kink.second,sub_neg_eq_add,add_comm,Shift.second]

theorem trio_second (j : Law.Trio) (x z : ℝ) :
    Shift.second (Law.trio j) x z =
      Spline.coef j.first * tent (edge knot) z x +
      Spline.coef j.middle * tent (edge (knot+knot)) z x +
      Spline.coef j.last * tent (edge Spline.pivot) z x := by
  simp only [← hinge,Law.trio,Shift.second]
  ring

theorem motion_val (b w t c a e z x : ℝ) :
    motion b w t c a e z x =
      lo b w x*(a*tent c z x - a*tent c z (x-t)) +
      hi b w x*(e*tent c z (x+t) - e*tent c z x) := by
  simp only [motion,ramps,Pi.sub_apply,Pi.add_apply,wave,tent,sub_zero,
    show x-(c+t) = x-t-c by ring,show x-(c-t) = x+t-c by ring]
  ring

theorem corners_val (b w t z : ℝ) (j k : Law.Trio) (x : ℝ) :
    corners b w t z j k x =
      lo b w x*(Shift.second (Law.trio j) x z - Shift.second (Law.trio j) (x-t) z) +
      hi b w x*(Shift.second (Law.trio k) (x+t) z - Shift.second (Law.trio k) x z) := by
  simp only [corners,Pi.add_apply,motion_val,trio_second]
  ring

def rem (f : Test) (j : Law.Trio) (y z : ℝ) :=
  Shift.second (fun r ↦ f.val r - Law.trio j r) y z

theorem rem_eq (f : Test) (j : Law.Trio) (y z : ℝ) :
    rem f j y z = Shift.second f.val y z - Shift.second (Law.trio j) y z := by
  unfold rem Shift.second
  ring

def regular (u : Front) (w t z : ℝ) (j k : Law.Trio) (x : ℝ) :=
  lo u.b w x*(rem (Law.flatLeft u) j x z - rem (Law.flatLeft u) j (x-t) z) +
  hi u.b w x*(rem (Law.flatRight u) k (x+t) z - rem (Law.flatRight u) k x z)

theorem split_probe (u : Front) (w z : ℝ) {t : ℝ} (p : 0 ≤ t) (j k : Law.Trio) :
    probe u.b w (leftBase u t) (rightBase u t) z =
      ledge u.b w t (u.shape.val u.b) z + corners u.b w t z j k + regular u w t z j k := by
  funext x
  simp only [probe,screen,zig_val,left_second u p,right_second u p,Pi.add_apply,corners_val,
    regular,rem_eq,ledge,Pi.sub_apply,wave]
  ring

theorem moves_of_regular {u : Front} (h : NearKnot u.b) (y : |u.shape.val u.b| ≤ 0.034)
    {j k : Law.Trio} (a : Law.Bounds j k)
    (r : ∀ t ∈ Ioo (0:ℝ) u.b, ∀ w ∈ Icc (0:ℝ) 0.055, ∀ z : ℝ, |z| ≤ 0.055 →
      Spectral.weight (regular u w t z j k) ≤ (47*z^2+4e-7)^2) :
    Moves u := by
  intro t ht w hw z hz
  have E := (ledge_bound u.b w ht.1.le y hz).add (corner_size w h ht.1.le hz a)
  have V : Signal (regular u w t z j k) := by
    have H : Signal (probe u.b w (leftBase u t) (rightBase u t) z) := screen_ok _ _ _ _
    rw [split_probe u w z ht.1.le j k] at H
    simpa only [add_sub_cancel_left] using H.sub E.regular
  have P : Size (regular u w t z j k) (47*z^2+4e-7) := ⟨V,by positivity,r t ht w hw z hz⟩
  rw [split_probe u w z ht.1.le j k]
  exact ((E.add P).mono (d := 2*radius z) (by unfold radius; exact le_of_eq (by ring))).energy

end Smooth

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Smooth.corners_val
#check @Smooth.split_probe
#check @Smooth.moves_of_regular
#print axioms Smooth.corners_val
#print axioms Smooth.split_probe
#print axioms Smooth.moves_of_regular
