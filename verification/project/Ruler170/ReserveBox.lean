module

public import Ruler170.ReserveAdjoint

/-! Cotas absolutas a escala entera para las combinaciones de las tablas de referencia. -/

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

def equalCaps (m : ℤ) : Caps := ⟨m,m,m⟩

theorem box_of_scan {m : ℤ} {U : Track} {n : ℕ} {u : Train} {d : Pulse}
    (hu : edge n ≤ 0.271)
    (hu' : (cropRow U n).test u = true)
    (h : (equalCaps m).scan Caps.origin u d = true)
    (l : u.length ≤ 1000)
    (last : xstart+n < d.1) : ∀ t ∈ Icc 0 (edge n), |valAt U t| ≤ (m : ℝ) + 1e63 := by
  intro t ht
  have H : edge xstart+t < edge d.1 := by
    have H := edge_lt.mpr last
    rw [point_add] at H
    exact lt_of_le_of_lt (by gcongr; exact ht.2) H
  have z : edge xstart+t ∈ Icc (edge xstart) 2 :=
    ⟨le_add_of_nonneg_right ht.1,by linarith only [start_value,ht.2,hu]⟩
  have a : edge Caps.origin.1 ≤ edge xstart+t := by
    apply le_trans _ z.1
    rw [start_value]
    norm_num [Caps.origin,edge]
  have e := Caps.estimate (c := (equalCaps m)) (by exact ⟨le_rfl,le_rfl⟩) h z a
    (fun p ↦ (H.not_ge p).elim)
  have f : (equalCaps m).target (edge xstart+t) = m := by
    unfold Caps.target
    split_ifs <;> rfl
  rw [← cropRow_eq U n ht.2,(cropRow U n).agree _ hu']
  rw [show Jets.E Caps.origin.2 (edge xstart+t-edge Caps.origin.1) = 0 from rfl,zero_add,f] at e
  have j : (u.length:ℝ) ≤ 1000 := by exact_mod_cast l
  linarith only [e,j]


def slide (p : List ℤ) := Track.start [(B,p)]

theorem slide_eq (p : List ℤ) {t : ℝ} (ht : 0 ≤ t) :
    valAt (slide p) t = Jets.E p t := by
  change Jets.read [(B,p)] (1+t) = _
  rw [read_cons,read_nil,add_zero,atom,edge_end,ite_eq_left (le_add_of_nonneg_right ht),
    add_sub_cancel_left]

theorem D0 {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u) :
    fixedD 0 = (Borel.slice u.H u.W).val := by
  rw [fixedD,basis_eq d,Gap.D,Front.ref,Front.adjusted]
  change (Borel.slice (u.H + (0:ℝ) • u.P) (u.W - (0:ℝ) • u.Y)).val = _
  rw [zero_smul,add_zero,zero_smul,sub_zero]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.box_of_scan
#check @Reserve.slide_eq
#check @Reserve.D0
#print axioms Reserve.box_of_scan
#print axioms Reserve.slide_eq
#print axioms Reserve.D0
