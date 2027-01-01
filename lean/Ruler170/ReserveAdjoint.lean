module

public import Ruler170.ReserveSlack

/-! La ecuación prolongada limita la deuda fija a un intervalo estricto por la izquierda. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Reserve
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact



def defectW (u : Front) := fixed 1 - right u.F u.W

theorem r_eq (u : Front) (k : Tilt) :
    u.r k = mean k.K (defectW u) := by
  rw [Front.r,Front.U,Switch.swap,defectW,Means.sub,Switch.const k.K probReal_univ]

theorem r₂_eq (u : Front) (k : Tilt) :
    u.r₂ k = mean k.K (mean u.law (defectW u)) := by
  change mean u.law (u.r k) = _
  rw [r_eq,Means.exchange]

theorem defect_value (u : Front) (x : ℝ) :
    (defectW u).val x = 1 - (u.a*u.W.val x + ∫ y, u.h y * u.W.val (x-y)) := by
  rw [defectW,Front.F,Switch.plus,Switch.smul,Switch.zero,sub_val,add_val,scale_val,fixed_val]
  exact congrArg (fun z ↦ 1 - (u.a*u.W.val x + z))
    (AtZero.low_eval (f := u.hT) u.primal.integrable u.W x)

variable {u : Front} {B : Source} {x : ℝ} (d : Domain B u) (e : Extended u)

theorem defect_zero (e : Extended u) (h : x ∈ Icc u.b 1.2) : (defectW u).val x = 0 := by
  rw [defect_value,e.adjoint x h,sub_self]

theorem defect_before (e : Extended u) (p : 0 ≤ x) (q : x < u.b) :
    (defectW u).val x = 1 - (Borel.slice u.H u.W).val x := by
  have H := e.offW x (fun h ↦ q.not_ge (by rw [abs_of_nonneg p] at h; exact h.1))
  rw [defect_value,H,mul_zero,zero_add,← left_read,Front.H,signed_read]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  change u.h y * u.W.val (x-y) = u.h y * u.W.val (y-x)
  rw [← neg_sub y x,e.even]

def Floor (u : Front) : Prop :=
  ∀ x ∈ Ico (u.b-0.16) u.b, (Borel.slice u.H u.W).val x ≤ 1

include d e

theorem r₂_pos (h : Floor u) (k : Tilt) (x : ℝ) (hx : x ∈ Icc u.b 1) :
    0 ≤ (u.r₂ k).val x := by
  obtain ⟨_,S⟩ := d.stationary
  have l := (axis_bounds S.1.start).1
  rw [r₂_eq,mean_apply]
  apply integral_nonneg_of_ae
  filter_upwards [k.band] with s hs
  rw [mean_apply]
  apply integral_nonneg_of_ae
  filter_upwards [d.support] with z hz
  change 0 ≤ (defectW u).val (x-s-z)
  have L : u.b-0.16 ≤ x-s-z := by linarith only [hx.1,hs.2,hz.2]
  rcases le_or_gt u.b (x-s-z) with a|a
  · rw [defect_zero e ⟨a,by linarith only [hx.2,hs.1,hz.1]⟩]
  rw [defect_before e (by linarith only [L,l]) a]
  exact sub_nonneg.mpr (h _ ⟨L,a⟩)

theorem fixed_pos (h : Floor u) (k : Tilt) : Positive (fixedDebt u k) :=
  (Positive.density (r₂_pos d e h k)).plus ((positive_P₁ d).cost u.b k)

theorem at_zero (h : Floor u) (k : Tilt) :
    (move u 0).available k = free u k := by
  rw [value_move,zero_smul,add_zero,(fixed_pos d e h k).loss]
  ring

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.r₂_eq
#check @Reserve.defect_before
#check @Reserve.fixed_pos
#check @Reserve.at_zero
#print axioms Reserve.r₂_eq
#print axioms Reserve.defect_before
#print axioms Reserve.fixed_pos
#print axioms Reserve.at_zero
