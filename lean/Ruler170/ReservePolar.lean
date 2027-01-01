module

public import Ruler170.ReserveShort

/-! Lectura de la parte par de la prueba mediante la respuesta a la derecha. -/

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



open Gap

def tangentD (t : ℝ) := (fixedD 1 t - fixedD (-1) t)/2

theorem over_rev (r s : X) (f : Test) (t : ℝ) :
    (Borel.slice r (Borel.slice s f)).val (-t) =
      (Borel.slice (Borel.corr r s) f).val t := by
  have E : shift (-t) (Borel.slice s f) = Borel.slice s (shift t f) := by
    refine Subtype.ext (funext fun x ↦ ?_)
    change (Borel.slice s f).val (x- -t) = _
    rw [slice_shift,sub_neg_eq_add]
  rw [← left_read,E,read_left,← left_read]

theorem over_both (u : Front) (t : ℝ) :
    (Borel.slice u.H (Borel.both u.H u.Y)).val (-t) =
      (Borel.slice (pair u) u.Y).val t + (Borel.slice (pair u) u.Y).val (-t) := by
  rw [Borel.both,map_add,add_val,over_rev,← over_right]
  rfl

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem tangent_at (t : ℝ) :
    tangentD t = (Borel.slice u.P u.W).val t - (Borel.slice u.H u.Y).val t := by
  have g (y : ℝ) : fixedD y = Gap.profile u u.W u.Y y := by
    rw [fixedD,basis_eq d]
    rfl
  simp only [tangentD,g,Gap.profile,slice_add,slice_smul,_root_.map_sub,map_smul,
    add_val,sub_val,scale_val]
  ring

theorem hp_front {t : ℝ} (h : t ∈ Icc (0:ℝ) 0.16) :
    (Borel.slice (Borel.corr u.H u.P) u.W).val t =
      u.a*(Borel.slice u.H u.Y).val (-t) - (Borel.slice u.H u.W).val (-t) +
      (Borel.slice (pair u) u.Y).val t + (Borel.slice (pair u) u.Y).val (-t) := by
  have E : (Borel.slice u.H (u.a • u.Y + Borel.both u.H u.Y)).val (-t) =
      (Borel.slice u.H (u.W + right u.P u.W)).val (-t) := by
    rw [Front.H,left_eval,left_eval]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    by_cases q : x ∈ Icc u.b 1
    · exact congrArg (u.h x * ·) ((extended d).response (x- -t)
        ⟨by linarith only [q.1,h.1],by linarith only [q.2,h.2]⟩)
    rw [u.primal.off x q,zero_mul,zero_mul]
  rw [map_add,map_smul,add_val,scale_val,over_both,map_add,add_val] at E
  rw [over_left _ _ (extended d).even]
  linarith only [E]

theorem probe_polar {t : ℝ} (h : t ∈ Icc (0:ℝ) 0.16) :
    (probe u).val t + (probe u).val (-t) =
      fixedD 0 t + 2*fixedD 0 (-t) + 1 + u.a*tangentD (-t) := by
  simp only [probe,add_val,sub_val,hp_front d h,hp_back d h,D0 d,tangent_at d]
  ring

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.over_both
#check @Reserve.tangent_at
#check @Reserve.hp_front
#check @Reserve.probe_polar
#print axioms Reserve.over_both
#print axioms Reserve.tangent_at
#print axioms Reserve.hp_front
#print axioms Reserve.probe_polar
