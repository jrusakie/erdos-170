module

public import Ruler170.LawOutside

/-! Enlace de las lecturas sobre los dos intervalos cerrados con los techos uniformes. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Law
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

structure Proof (U V : Jets.Track) (q : Spline.Data) (j : Trio) (m : ℤ) : Prop where
  front : Verified (errorT U q j) (band 0 100)
  back : Verified (errorT V q j) (band 100 116)
  curve : Spline.Bounded q [ceiling m]

theorem Proof.transfer {U V : Jets.Track} {q : Spline.Data} {j : Trio} {m : ℤ}
    (c : Proof U V q j m) (f : Test)
    (l : ∀ x ∈ Icc (0:ℝ) 1, |f.val x - actual U x| ≤ 1e-9)
    (r : ∀ x ∈ Icc (1:ℝ) 1.16, |f.val x - actual V x| ≤ 1e-9) :
    Fit f q j m := by
  refine ⟨?_,c.curve⟩
  intro x hx
  rcases le_or_gt x 1 with h|h
  · have H := accuracy (t := x) c.front (by norm_num; exact ⟨hx.1,h⟩)
    exact (abs_sub_le _ _ _).trans ((add_le_add (l x ⟨hx.1,h⟩) H).trans (by norm_num))
  have H := accuracy (t := x) c.back (by norm_num; exact ⟨h.le,by linarith only [hx.2]⟩)
  exact (abs_sub_le _ _ _).trans ((add_le_add (r x ⟨h.le,hx.2⟩) H).trans (by norm_num))

theorem make_tables {n : ℤ} (v : |Gap.Curve.coeff n| ≤ 0.01)
    {q r : Spline.Data} {j k : Trio} (c : Bounds j k)
    (l : Proof (frontO n) (backO n) q j 14) (t : Proof (frontI n) (backI n) r k 10) :
    Tables (Gap.Curve.coeff n) := by
  have E := verified_residuals.narrow.toTables
  obtain ⟨a,b,h,w,S⟩ := E.arc.solve
  obtain ⟨g,P⟩ := (E.variation S.1).exists
  have u := v.trans (by norm_num : (0.01:ℝ) ≤ 1)
  unfold Tables
  rw [basis,basis_exists.choose_spec S P]
  refine ⟨q,r,j,k,c,l.transfer _ ?_ ?_,t.transfer _ ?_ ?_⟩
  · intro x hx
    rw [frontO_eq]
    exact (left_front S P u hx).trans (by norm_num)
  · intro x hx
    rw [backO_eq n (zero_le_one.trans hx.1)]
    exact (left_back S P v hx).trans (by norm_num)
  · intro x hx
    rw [frontI_eq]
    exact (right_front S P u hx).trans (by norm_num)
  intro x hx
  rw [backI_eq n (zero_le_one.trans hx.1)]
  exact (right_back S P u hx.1).trans (by norm_num)

end Law

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Law.Proof.transfer
#check @Law.make_tables
#print axioms Law.Proof.transfer
#print axioms Law.make_tables
