module

public import Ruler170.ReserveNormalize

/-! La tarifa de varianza pequeña a partir de los momentos del filtro. -/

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

theorem first_wide : -450*u.V ≤ first u k ∧ first u k ≤ 383*u.V := by
  obtain ⟨a,b⟩ := abs_le.mp (smooth_wide d k)
  obtain ⟨c,e⟩ := abs_le.mp (origin_cap d k)
  obtain ⟨f,g⟩ := abs_le.mp (edgeY_cap d k)
  obtain ⟨i,j⟩ := shoulder_wide d h
  obtain ⟨l,m⟩ := tiltSlack_bounds d k
  obtain ⟨o,p⟩ := abs_le.mp (lawDouble_cap d r h)
  rw [first_eq d]
  have z := law_pos d
  constructor
  · linarith only [a,c,f,j,m,o,h.top z,z]
  linarith only [b,e,g,i,l,p,h.top z,z]

theorem tariff_short (w : short u.V) : tariff u.V u.β ≤ u.available k := by
  obtain ⟨a,b⟩ := first_wide d r h
  apply tariff_of_first d r h <;> rw [linearRate,ite_eq_left w] <;> linarith only [a,b,law_pos d]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.first_wide
#check @Reserve.tariff_short
#print axioms Reserve.first_wide
#print axioms Reserve.tariff_short
