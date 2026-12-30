module

public import Ruler170.ReserveQuadratic

/-! Identidad de la respuesta en el origen y polinomio leído por las tres filas del hueco. -/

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
def anchor (u : Front) := read u.W (pp u) / 2 + read u.Y u.H

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem anchor_eq : read u.W u.P - read u.Y u.H = -2 * anchor u := by
  have t := AtZero.tangent_null d u.Y
    (fun x hx ↦ (extended d).offY x (fun H ↦ hx.not_ge H.1))
  have p : read (u.a • u.Y + Borel.both u.H u.Y) u.P =
      read (u.W + right u.P u.W) u.P := by
    rw [Front.P,signed_read,signed_read]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases h : x ∈ Icc u.b 1
    · exact congrArg (u.p x * ·) ((extended d).base x h)
    simp only [u.slope.off x h,zero_mul]
  rw [AtZero.tangent,Affine.add,Affine.add,Affine.scale] at t
  rw [read_add,read_smul,read_both,read_add,read_right] at p
  rw [anchor,pp]
  linarith only [t,p]

theorem fixed_at (y : ℝ) :
    fixedD y 0 = read u.W u.H - 2*y*anchor u - y^2*read u.Y u.P := by
  rw [fixedD,basis_eq d,Gap.D,slice_origin]
  change read (u.W - y • u.Y) (u.H + y • u.P) = _
  rw [read_sub,read_smul,Affine.add,Affine.scale,Affine.add,Affine.scale]
  linarith only [congrArg (y * ·) (anchor_eq d)]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.anchor_eq
#check @Reserve.fixed_at
#print axioms Reserve.anchor_eq
#print axioms Reserve.fixed_at
