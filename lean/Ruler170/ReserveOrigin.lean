module

public import Ruler170.ReserveDelta

/-! El error en el extremo inicial se obtiene del mismo encadenamiento de pulsos. -/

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



open Jets Gap Gap.Curve

theorem scan_seed {c : Caps} {a : Pulse} {u : Train} {m : ℤ} {v : List ℤ}
    (h : c.scan a u (xstart,m::v) = true) :
    a.1 ≤ xstart ∧
    |Jets.E a.2 (edge xstart-edge a.1) + Jets.read u (edge xstart) - m| ≤
      (u.length:ℝ)*1e60 := by
  induction u generalizing a with
  | nil =>
    rw [Caps.scan,beq_iff_eq] at h
    subst a
    simp [E_zero,read_nil]
  | cons p u ih =>
    rw [Caps.scan,Bool.and_eq_true] at h
    obtain ⟨l,_,s,_⟩ := Caps.cell_ok h.1
    obtain ⟨b,t⟩ := ih h.2
    change p.1 ≤ xstart at b
    have e := edge_le.mpr b
    refine ⟨l.trans b,?_⟩
    rw [read_cons,Jets.atom,ite_eq_left e,List.length_cons,Nat.cast_add,Nat.cast_one]
    change |Jets.E (Enclose.add (Jets.move (p.1-a.1) a.2) p.2) (edge xstart-edge p.1) +
      Jets.read u (edge xstart) - m| ≤ _ at t
    rw [E_add] at t
    have r := (advance (p := a.2) l ⟨e,by rw [start_value]; norm_num⟩).trans (Caps.finite _ s)
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp t,abs_le.mp r]

theorem row_seed {c : Caps} {n : ℕ} {u w : Train} {U : Track} {m : ℤ} {v : List ℤ}
    {d p : Pulse} (a : (cropRow U n).test (u ++ (p :: w)) = true)
    (h : c.scan Caps.origin u (xstart,m::v) = true)
    (t : c.scan (xstart,m::v) (p :: w) d = true)
    (l : u.length ≤ 1000) (e : xstart < p.1) :
    |valAt U 0 - m| ≤ 1e63 := by
  have E := (scan_seed h).2
  rw [show Jets.E Caps.origin.2 (edge xstart-edge Caps.origin.1) = 0 from rfl,zero_add] at E
  have I : 0 ≤ edge n := by unfold edge; positivity
  rw [← cropRow_eq U n I,add_zero,(cropRow U n).agree _ a,Jets.read_add]
  rw [Caps.scan,Bool.and_eq_true] at t
  have R := edge_lt.mpr e
  have S : edge xstart < edge (Caps.step (xstart,m::v) p).1 := R
  rw [read_cons,Jets.atom,ite_eq_right R.not_ge,Caps.before t.2 S,zero_add,add_zero]
  have w : (u.length:ℝ) ≤ 1000 := by exact_mod_cast l
  linarith only [E,w]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.scan_seed
#check @Reserve.row_seed
#print axioms Reserve.scan_seed
#print axioms Reserve.row_seed
