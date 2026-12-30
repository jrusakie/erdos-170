module

public import Ruler170.LawRemainder

/-! Lectura de las tres rampas y de la interpolante con una escala común. -/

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

open Ruler170.Jets
open Stationary Stationary.Solution

def encode (q : Spline.Data) (j : Trio) :=
  Track.start ((knot,[0,j.first*10^166]) :: (knot+knot,[0,j.middle*10^166]) ::
    (Spline.encode q j.last).seq)

theorem one_ramp (i : ℕ) (u : ℤ) (x : ℝ) :
    atom (i,[0,u*10^166]) x = (10:ℝ)^180 * (Spline.coef u * Polygon.hinge (edge i) x) := by
  rw [atom,Polygon.hinge,Spline.coef]
  dsimp only
  rcases le_or_gt (edge i) x with h|h
  · rw [ite_eq_left h,max_eq_left (sub_nonneg.mpr h)]
    norm_num [Jets.E,val]
    ring
  rw [ite_eq_right h.not_ge,max_eq_right (sub_nonpos.mpr h.le)]
  ring

theorem encoded (q : Spline.Data) (j : Trio) {x : ℝ} (p : 0 ≤ x) :
    read (encode q j).seq x = (10:ℝ)^180 * model q j x := by
  change read ((knot,[0,j.first*10^166]) :: (knot+knot,[0,j.middle*10^166]) ::
    (Spline.encode q j.last).seq) x = _
  rw [read_cons,read_cons,one_ramp,one_ramp,Spline.code_eq _ _ p,Spline.model,model,trio]
  ring

def errorT (U : Track) (q : Spline.Data) (j : Trio) :=
  Polygon.diff U (GapNumeric.timesInt (10^19) (encode q j))

def actual (U : Track) (x : ℝ) := read U.seq x / (10:ℝ)^199

def band (l r : ℕ) : List Wall := [⟨l,r,10^12⟩]

theorem accuracy {t : ℝ} {q : Spline.Data} {j : Trio} {U : Track} {l r : ℕ}
    (e : Verified (errorT U q j) (band l r))
    (h : t ∈ Icc (l/100:ℝ) (r/100:ℝ)) :
    |actual U t - model q j t| ≤ 1e-9 := by
  have P : 0 ≤ t := le_trans (by positivity) h.1
  have H := e ⟨l,r,10^12⟩ List.mem_cons_self t (show
      t ∈ Icc (Spline.start l) (Spline.start r) by rwa [Spline.start_eq,Spline.start_eq])
  change |read (Polygon.diff U (GapNumeric.timesInt (10^19) (encode q j))).seq t /
    (10:ℝ)^180| + 4e-12 ≤ ((10^12:ℕ):ℝ)/100 at H
  rw [Polygon.difference] at H
  have W : read (GapNumeric.timesInt (10^19) (encode q j)).seq t = 10^199 * model q j t := by
    change read (Jets.scale (10^19) (encode q j).seq) t = _
    rw [read_scale,encoded _ _ P]
    push_cast
    ring
  rw [W] at H
  push_cast at H
  have J := (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 4e-12)).trans H
  rw [actual,abs_le]
  constructor <;> linarith only [abs_le.mp J]

end Law

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Law.one_ramp
#check @Law.encoded
#check @Law.accuracy
#print axioms Law.one_ramp
#print axioms Law.encoded
#print axioms Law.accuracy
