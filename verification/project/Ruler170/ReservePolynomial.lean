module

public import Ruler170.ReserveSplit

/-! Polinomio cúbico exacto del saldo para todos los valores de la coordenada, con A y la ley fijos. -/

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



variable (u : Front) (k : Tilt)

def move (z : ℝ) : Front := { u with β := z }

def free := u.TW k + u.KKterm k - read u.hT (fixedDebt u k)

def first := read (u.r₂ k) u.P + read (u.r k) Borel.origin + read (u.q k) u.H -
  read (u.l k) u.P + read (u.Z k) (u.P₀+u.P₁) -
  read u.hT (slopeDebt u k) - read u.pT (fixedDebt u k)

def second := -form (u.U k) u.π₀ u.π₀ / 2 + read (u.q k) u.P +
  read (u.Z k) u.ρ - read u.pT (slopeDebt u k)

def third := read (u.Z k) u.U₂

theorem debt_move (z : ℝ) :
    (move u z).debt k = fixedDebt u k + z • slopeDebt u k :=
  split_debt _ _

theorem value_move (z : ℝ) :
    (move u z).available k = free u k + z*first u k + z^2*(second u k + z*third u k)
      - negative (fixedDebt u k + z • slopeDebt u k) / u.A := by
  rw [Front.available,debt_move]
  change u.TW k + u.KKterm k + z * read (u.r₂ k) u.P +
    z * (read (u.r k) Borel.origin + read (u.q k) u.H - read (u.l k) u.P +
      read (u.Z k) (u.P₀+u.P₁)) +
    z^2 * (-form (u.U k) u.π₀ u.π₀ / 2 + read (u.q k) u.P +
      read (u.Z k) u.ρ + z * read (u.Z k) u.U₂) -
    read (u.hT + z • u.pT) (fixedDebt u k + z • slopeDebt u k) -
    negative (fixedDebt u k + z • slopeDebt u k) / u.A = _
  rw [sub_left_inj,read_add,read_smul,Affine.add u.hT,Affine.add u.pT,Affine.scale,Affine.scale,
    free,first,second,third]
  ring

theorem value : u.available k = free u k + u.β*first u k +
    u.β^2*(second u k + u.β*third u k) - negative (u.debt k) / u.A := by
  rw [split_debt]
  exact value_move u k u.β

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.debt_move
#check @Reserve.value_move
#check @Reserve.value
#print axioms Reserve.debt_move
#print axioms Reserve.value_move
#print axioms Reserve.value
