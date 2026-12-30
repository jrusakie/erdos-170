module

public import Ruler170.ReserveBeltFine

/-! La tarifa en las dos franjas a partir del segundo y cuarto momentos. -/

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

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

variable {k : Tilt} (r : u.V ≤ 0.00001622) (h : Budget k u.V)

include r h

theorem first_long (w : ¬ short u.V) :
    -68*u.V ≤ first u k ∧ first u k ≤ 30*u.V := by
  have P : 2.24e-8 ≤ u.V := by
    unfold short Assembly.cut at w
    linarith only [w]
  have C := h.two
  rw [ite_eq_right w] at C
  obtain ⟨a,b⟩ := center_price d r h w
  obtain ⟨c,e⟩ := edgeY_fine d k
  obtain ⟨f,g⟩ := shoulder_bounds d (ramp_fine d) k
  obtain ⟨j,l⟩ := tiltSlack_bounds d k
  obtain ⟨m,n⟩ := abs_le.mp (lawDouble_cap d r h)
  rw [first_eq d]
  constructor
  · linarith only [a,c,g,l,m,P,C]
  linarith only [b,e,f,j,n,P,C]

theorem tariff_proved : tariff u.V u.β ≤ u.available k := by
  by_cases w : short u.V
  · exact tariff_short d r h w
  obtain ⟨a,b⟩ := first_long d r h w
  apply tariff_of_first d r h <;> rw [linearRate,ite_eq_right w] <;> linarith only [a,b,law_pos d]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.first_long
#check @Reserve.tariff_proved
#print axioms Reserve.first_long
#print axioms Reserve.tariff_proved
