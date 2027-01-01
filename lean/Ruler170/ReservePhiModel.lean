module

public import Ruler170.ReserveCenterPrice
public import Ruler170.ReservePhiURows
public import Ruler170.ReservePhiLRows

/-! Una misma autocorrelación en los dos lados del nudo. -/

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

theorem box_extended {m : ℤ} {U : Track} {n : ℕ} {u : Train} {d : Pulse}
    (hu : edge n ≤ 0.8)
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

def phiRef (t : ℝ) := approx true forward forward (1+t)

theorem scalar_phi (t : ℝ) :
    valAt ((Track.start hNeg).times (Track.start hPos)) t = 1e180*phiRef t := by
  rw [← hNeg_eq,← hPos_eq,phiRef,approx,operation,evalT]
  change Jets.read _ _ = _
  rw [show (1e180:ℝ) = ((Jets.S*Jets.S:ℤ):ℝ) by norm_num [Jets.S],
    mul_div_cancel₀ _ (by rw [Int.cast_mul]; exact mul_ne_zero S_pos.ne' S_pos.ne')]
  rfl

def face (c a b : ℤ) := proposal
  [c*10^169-a*(knot:ℤ)*10^133,a*10^178] [0,b*10^178]

theorem face_eq (c a b : ℤ) {t : ℝ} (h : 0 ≤ t) :
    valAt (face c a b) t = 1e180 * ((c:ℝ)*1e-11 + (a:ℝ)*0.01*(t-b₀) +
      (b:ℝ)*0.01*max (t-b₀) 0) := by
  rw [face,proposal_eq _ _ h,extra,Gap.splice]
  split
  · next e =>
    rw [max_eq_left (sub_nonneg.mpr e)]
    norm_num [pol,E_eq,horner,b₀,knot]
    ring
  next e =>
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge e))]
    norm_num [pol,E_eq,horner,b₀,knot]
    ring

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.scalar_phi
#check @Reserve.face_eq
#print axioms Reserve.scalar_phi
#print axioms Reserve.face_eq
