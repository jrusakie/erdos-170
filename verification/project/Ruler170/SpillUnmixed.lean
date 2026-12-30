module

public import Ruler170.SpillJetLift
public import Ruler170.SpillDistant

/-! El mismo multiplicador a ambos lados de b, antes de promediar. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary

def raw (u : Front) : Test :=
  fixed 1 - right u.H u.W + u.β • (Borel.both u.H u.Y - right u.P u.W)

theorem raw_apply (u : Front) (t : ℝ) :
    (raw u).val t = 1 - (right u.H u.W).val t +
      u.β*((Borel.both u.H u.Y).val t - (right u.P u.W).val t) := rfl

theorem after_raw (u : Front) (k : Tilt) (t : ℝ) :
    u.after k t = (mean k.K (raw u)).val t + u.β^2 * (Borel.both u.P (u.Z k)).val t := by
  rw [Front.after,Front.r,Front.F,Switch.plus,Switch.smul,Switch.zero,sub_val,add_val,
    scale_val,Front.U,Front.Z,raw,Means.add,Means.sub,Means.smul,Means.sub,
    Switch.const k.K (by simp),← Switch.swap,← Switch.commute _ k.symm,← Switch.swap,
    add_val,scale_val,sub_val,sub_val]
  ring

variable {u : Front}

theorem raw_right (e : Extended u) {x : ℝ} (h : x ∈ Icc u.b 1.2) :
    (raw u).val x = (u.a+u.β)*u.W.val x - u.a*u.β*u.Y.val x := by
  let H : Test := ⟨u.h,u.primal.meas,u.primal.bdd⟩
  have E : 1 - (right u.H u.W).val x = u.a*u.W.val x := by
    rw [Front.H,AtZero.low_eval (f := H) u.primal.integrable]
    exact sub_eq_of_eq_add (e.adjoint x h).symm
  have F : (Borel.both u.H u.Y).val x - (right u.P u.W).val x =
      u.W.val x - u.a*u.Y.val x := by linarith only [e.response x h]
  rw [raw_apply,E,F]
  ring

variable {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem raw_left {x : ℝ} (h : x ∈ Ico 0.05 u.b) :
    1.25*x-0.118 + 2*(u.β+0.004679) ≤ (raw u).val x := by
  obtain ⟨w,S⟩ := d.stationary
  have e := (verified_residuals.narrow.toTables.arc.locate S).2.2.1
  have j : x ∈ Ico 0.05 b₀ := ⟨h.1,h.2.trans (sub_pos.mp e)⟩
  have l : x ∈ Icc (0:ℝ) 1 := ⟨by linarith only [j.1],j.2.le.trans (axis_one centre_mem)⟩
  have C := Jets.Rim.minorant j
  have R := Jets.Rim.upper_var j
  have B := S.rim_height l
  have T := S.rim_variation d.variation l
  let v := (S.stencil (S.answerY d.variation)).val x -
    (right (signed u.p d.variation.piece.integrable) S.extension).val x
  have r : 2 ≤ v ∧ v ≤ 5.250001-8.5*x := by
    unfold v
    constructor <;> linarith only [R.1,R.2,abs_le.mp T,j.2,(axis_bounds centre_mem).2]
  have P := mul_le_mul_of_nonneg_left r.1
    (by linarith only [d.limits.1] : 0 ≤ u.β+0.004679)
  have L := d.variation
  rw [exactSource_eq A Z S L] at d
  rw [raw_apply,d.first,d.second]
  change _ ≤ 1 - (right (signed u.h S.1.integrable) S.extension).val x + u.β*v
  linarith only [P,C,r.2,abs_le.mp B,j.2,(axis_bounds centre_mem).2]

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @after_raw
#check @raw_right
#check @raw_left
#print axioms after_raw
#print axioms raw_right
#print axioms raw_left
