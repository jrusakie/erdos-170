module

public import Ruler170.ReservePay

/-! Cancelación de las dos variaciones en el término cuadrático y lectura exacta del cúbico. -/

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
variable (u : Front) (k : Tilt)

def pp := Borel.corr u.P u.P
def boundary := read u.pT (Affine.cost u.b k (upperSlope u))

theorem third_eq :
    third u k = read (mean u.law (u.Z k)) u.P + read (u.Z k) (pp u) := by
  rw [third, Front.U₂, Affine.add, Front.K, ← read_right]
  rfl

theorem lower_cost :
    read u.pT (slopeDebt u k) =
      -read (mean u.law (u.U k)) u.P - read (u.U k) (pp u) +
        (u.a*read (mean u.law (u.Z k)) u.P + read (u.Z k)
          (Borel.corr u.H u.P + Borel.corr u.P u.H)) -
        read (mean k.K u.loA) u.P + boundary u k := by
  rw [slopeDebt,Affine.add,supported_read (f := u.pT) u.slope]
  change read (lowerSlope u k) u.P + boundary u k = _
  rw [lowerSlope,read_sub,Front.response,read_add,read_sub,neg_read,read_add,read_smul,
    read_both,read_right u.P,Front.w₂,Front.q,sub_sub_cancel]
  rfl

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem diagonal_zero :
    form (u.U k) u.π₀ u.π₀ = 2*read (u.U k) u.P + read (u.U k) (pp u) := by
  rw [Front.π₀,(Borel.form (u.U k)).map_add,LinearMap.add_apply,form_origin,Affine.add,
    (Borel.form (u.U k) u.P).map_add,form_symmetric (f := u.U k) (k.even _ (extended d).even) u.P Borel.origin,
    form_origin,at_origin,U_zero d k (by norm_num)]
  change 0 + _ + (read (u.U k) u.P + read (u.U k) (pp u)) = _
  ring

theorem second_eq :
    second u k = read (u.U k) (pp u) / 2 + read (mean u.law (u.Z k)) u.H +
      read (mean k.K u.loA) u.P - boundary u k := by
  rw [second,diagonal_zero k d,lower_cost,Front.q,read_sub,Front.ρ,Affine.add,
    Front.K, ← read_right u.J,Affine.add,Affine.scale]
  change -_ / 2 + (read (u.U k) u.P - read (mean u.law (u.U k)) u.P) +
    (read (mean u.law (u.Z k)) u.H + u.a*read (mean u.law (u.Z k)) u.P + _) - _ = _
  ring

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.third_eq
#check @Reserve.lower_cost
#check @Reserve.diagonal_zero
#check @Reserve.second_eq
#print axioms Reserve.third_eq
#print axioms Reserve.lower_cost
#print axioms Reserve.diagonal_zero
#print axioms Reserve.second_eq
