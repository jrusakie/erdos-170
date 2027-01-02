module

public import Ruler170.LawBent

/-! Suficiencia de cuatro tablas fijas para controlar el término de la ley. -/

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

def Tables (β : ℝ) : Prop :=
  ∃ (q r : Spline.Data) (a e : Trio), Bounds a e ∧
    Fit (flatLeft (basis β)) q a 14 ∧ Fit (flatRight (basis β)) r e 10

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)
    {k : Tilt} (p : Profiles k) (v : p.Even) (h : Light k) (t : u.V ≤ 0.00001622)
include d v h t

theorem smooth_bound (m : pulses p u ≤ 8.1e-9) {β : ℝ} (T : Tables β) :
    Shares.power (smooth p (atBeta u β)) ≤ 0.002^2 := by
  obtain ⟨q,r,a,e,C,F,G⟩ := T
  rw [basis_eq d] at F G
  let f := flatLeft (atBeta u β)
  let g := flatRight (atBeta u β)
  let l := mean u.law f-f-corner d a
  let w := g-mean u.law g+corner d e
  have P : ∀ x ∈ Wide.pad, |l.val x| ≤ 0.00023 := by
    intro x hx
    apply (regular d F x hx).trans
    norm_num
    linarith only [t]
  have Q : ∀ x ∈ Wide.pad, |w.val x| ≤ 0.000164 := by
    intro x hx
    have H : w = -(mean u.law g-g-corner d e) := by unfold w; abel
    rw [H]
    change |-(mean u.law g-g-corner d e).val x| ≤ _
    rw [abs_neg]
    apply (regular d G x hx).trans
    norm_num
    linarith only [t]
  have R := column (begin_bound d).1 (begin_bound d).2 p v h l w P Q
  have U := trio_power d p v m C
  have id : smooth p (atBeta u β) = contours p u.b (corner d a) (-corner d e) +
      contours p u.b l w := by
    rw [← contours_add]
    change contours p u.b (mean u.law f-f) (g-mean u.law g) = _
    unfold l w
    congr 1 <;> abel
  rw [id]
  exact (power_sum (contour_valid p _ _ _) (contour_valid p _ _ _)
    (by norm_num) (by norm_num) U R).trans (by norm_num)

theorem from_tables (m : Ready k u.V) (s : Edges Tables) :
    Edges fun a ↦ LawBound (atBeta u a) p := by
  have L := limits d p m
  exact both d p v L.jump ⟨smooth_bound d p v h t L.slope s.1,
    smooth_bound d p v h t L.slope s.2⟩

end Law

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Law.smooth_bound
#check @Law.from_tables
#print axioms Law.smooth_bound
#print axioms Law.from_tables
