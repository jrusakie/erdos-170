module

public import Ruler170.GapTrackError

/-! Una cota entera para el tren recortado basta hasta el extremo cerrado anterior al último impulso. -/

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

open Stationary Stationary.Solution Enclose

namespace Curve

open Exact.Short Jets

def targetCaps : Caps := ⟨2*10^213,2*10^213,2*10^213⟩

def BoundsOn (U : Track) (n : ℕ) :=
  ∀ t ∈ Icc 0 (edge n), |valAt U t| ≤ 4*10^213

theorem bounds_of_scan {U : Track} {n : ℕ} {u : Train} {d : Pulse}
    (hu : edge n ≤ 0.271)
    (hu' : (cropRow U n).test u = true)
    (h : targetCaps.scan Caps.origin u d = true)
    (l : u.length ≤ 1000)
    (last : xstart+n < d.1) : BoundsOn U n := by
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
  have e := Caps.estimate (c := targetCaps) (by exact ⟨le_rfl,le_rfl⟩) h z a
    (fun p ↦ (H.not_ge p).elim)
  have f : targetCaps.target (edge xstart+t) = 2*10^213 := by
    unfold Caps.target
    split_ifs <;> rfl
  rw [← cropRow_eq U n ht.2,(cropRow U n).agree _ hu']
  rw [show Jets.E Caps.origin.2 (edge xstart+t-edge Caps.origin.1) = 0 from rfl,zero_add,f] at e
  have j : (u.length:ℝ) ≤ 1000 := by exact_mod_cast l
  push_cast at e
  linarith only [e,j]

theorem near {i : Node} {u : ℤ → Track} {f : ℝ → ℝ → ℝ} (e : Encodes u f)
    {p q : List ℤ} {n : ℕ} (w : BoundsOn (residue i u p q) n)
    {t : ℝ} (h : t ∈ Icc 0 (edge n)) :
    |i.atRow f t - (pol p t + extra q t)| ≤ 0.0000002 := by
  have a := w t h
  rw [residue_eq i e p q h.1,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2*10^220)] at a
  linarith only [a]

def dRow (i : Node) (p : Piece) := residue i leadD p.d []
def rRow (i : Node) (p : Piece) := residue i leadR p.r p.h
def nRow (i : Node) (p : Piece) := residue i fullN p.n []

def shortEnd : ℕ := 16*10^43
def longEnd : ℕ := 271*10^42

theorem short_eq : edge shortEnd = 0.16 := by norm_num [shortEnd,edge,B]
theorem long_eq : edge longEnd = 0.271 := by norm_num [longEnd,edge,B]

theorem of_bounds {i : Node} {P : Piece}
    (a : BoundsOn (dRow i P) shortEnd) (b : BoundsOn (rRow i P) longEnd)
    (c : BoundsOn (nRow i P) shortEnd) : Matches i P := by
  have z (t : ℝ) : extra [] t = 0 := by
    rw [extra,splice]
    split <;> simp [pol,Jets.E,Jets.val]
  constructor
  · intro t h
    rw [← short_eq] at h
    simpa only [z,add_zero] using
      near (f := headPlus) (fun n t _ ↦ leadD_eq n t) a h
  · intro t h
    rw [← long_eq] at h
    exact near (f := positiveRow) (fun n t _ ↦ leadR_eq n t) b h
  · intro t h
    rw [← short_eq] at h
    simpa only [z,add_zero] using
      near (f := negativeRow) (fun n _ h ↦ fullN_eq n h) c h

end Curve

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.Curve.bounds_of_scan
#check @Gap.Curve.of_bounds
#print axioms Gap.Curve.bounds_of_scan
#print axioms Gap.Curve.of_bounds
