module

public import Ruler170.GapTerminal

/-! Cancelación del término de masa antes de estimar el hueco. -/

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

theorem slice_origin (r : X) (f : Test) : (Borel.slice r f).val 0 = read f r := by
  have e : shift 0 f = f := Subtype.ext (funext fun x ↦ congrArg f.val (sub_zero x))
  change read (shift 0 f) r = _
  rw [e]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem w_hole {x : ℝ} (h : |x| < u.b) : u.W.val x = 0 := by
  obtain ⟨w,S⟩ := d.stationary
  rw [exactSource_eq A Z S d.variation] at d
  rw [d.first]
  exact S.extension_off x (fun H ↦ h.not_ge H.1)

theorem U_zero (k : Tilt) {t : ℝ} (h : |t| ≤ 0.05) : (u.U k).val t = 0 := by
  rw [Front.U,mean_apply]
  apply integral_eq_zero_of_ae
  filter_upwards [k.band] with z hz
  obtain ⟨a,b⟩ := abs_le.mp h
  exact w_hole d (abs_lt.mpr ⟨by linarith only [a,hz.2,(begin_bound d).1],
    by linarith only [b,hz.1,(begin_bound d).1]⟩)

theorem right_U (k : Tilt) (x : X) : right x (u.U k) = Borel.slice x (u.U k) := by
  have e : ∀ t, u.W.val (-t) = u.W.val t := by
    obtain ⟨w,S⟩ := d.stationary
    rw [exactSource_eq A Z S d.variation] at d
    rw [d.first]
    exact S.extension_even
  have v : rev (u.U k) = u.U k := Subtype.ext (funext (k.even u.W e))
  rw [right,v]

theorem before_eq (k : Tilt) (t : ℝ) :
    u.before k t =
      read (mean u.law (mean k.K u.adjusted)) u.ref -
      (Borel.slice u.ref (mean k.K u.adjusted)).val t -
      u.A * (mean u.law (mean k.K u.adjusted)).val t := by
  have a : u.A = u.a+u.β-u.γ := by linarith only [d.shift]
  have e : mean k.K u.adjusted = u.U k - u.β • u.Z k := by
    rw [Front.adjusted,Means.sub,Means.smul]; rfl
  have l : right u.J (u.U k) = mean u.law (u.U k) := rfl
  have b : read (u.Z k) (u.K u.ref) = read (mean u.law (u.Z k)) u.ref :=
    (read_right u.J (u.Z k) u.ref).symm
  have r : read (u.U k) u.ref = read (u.U k) u.H + u.β * read (u.U k) u.P := by
    rw [Front.ref,(read _).map_add,(read _).map_smul,smul_eq_mul]
  have j : Borel.slice u.ref (u.U k) =
      Borel.slice u.H (u.U k) + u.β • Borel.slice u.P (u.U k) := rfl
  have n := U_zero d k (t := 0) (by norm_num)
  simp only [Front.before,Front.r,Front.F,Front.q,Switch.plus,Switch.smul,Switch.zero,
    l,right_U d k u.H,right_U d k u.P,b,e,Means.sub,Means.smul,read_sub,read_smul,
    _root_.map_sub (Borel.slice u.ref),(Borel.slice u.ref).map_smul,
    j,sub_val,add_val,scale_val,fixed_val,slice_origin,r,n,a]
  ring

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.w_hole
#check @Gap.U_zero
#check @Gap.right_U
#check @Gap.before_eq
#print axioms Gap.w_hole
#print axioms Gap.U_zero
#print axioms Gap.right_U
#print axioms Gap.before_eq
