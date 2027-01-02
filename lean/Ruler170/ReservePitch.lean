module

public import Ruler170.ReserveTilt

/-! Conversión de las diferencias de correlaciones a las dos pendientes junto al nudo. -/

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

def zRef (t : ℝ) :=
  approx true dual Enclose.slope (1+t) - approx true yData forward (1+t)

def tRef (t : ℝ) :=
  approx true forward Enclose.slope (1+t) + approx true Enclose.slope forward (1+t)

def zTrack := ((Track.start vNeg).times (Track.start pPos)).plus
  (timesInt (-1) ((Track.start yNeg).times (Track.start hPos)))

def tTrack := ((Track.start hNeg).times (Track.start pPos)).plus
  (timesInt 1 ((Track.start pNeg).times (Track.start hPos)))

theorem zTrack_eq (x : ℝ) : valAt zTrack x = 10^180*zRef x := by
  rw [zTrack,val_plus,val_times]
  simp only [zRef,approx,operation,evalT,
    vNeg_eq,pPos_eq,yNeg_eq,hPos_eq,valAt,Track.start,Track.times,
    show ((Jets.S*Jets.S:ℤ):ℝ) = 10^180 by norm_num [Jets.S]]
  push_cast
  ring

theorem tTrack_eq (x : ℝ) : valAt tTrack x = 10^180*tRef x := by
  rw [tTrack,val_plus,val_times]
  simp only [tRef,approx,operation,evalT,
    hNeg_eq,pPos_eq,pNeg_eq,hPos_eq,valAt,Track.start,Track.times,
    show ((Jets.S*Jets.S:ℤ):ℝ) = 10^180 by norm_num [Jets.S]]
  push_cast
  ring

def bias (U : Track) (a c : ℤ) := U.plus
  (timesInt (-1) (slide [a*10^169-c*10^131*(knot:ℤ),c*10^176]))

theorem test_bias {U : Track} {f : ℝ → ℝ} (a c : ℤ)
    (E : ∀ t, valAt U t = 10^180*f t)
    {w : Train} {d : Pulse} (hw : (cropRow (bias U a c) knot).test w = true)
    (hh : (equalCaps (5*10^179)).scan Caps.origin w d = true)
    (l : w.length ≤ 1000) (last : xstart+knot < d.1)
    {t : ℝ} (ht : t ∈ Icc 0 b₀) :
    |f t - (a/10^11 - c/10^4*(b₀-t))| ≤ 0.500000000001 := by
  have P := box_of_scan (by rw [knot_eq]; norm_num [b₀]) hw hh l last t (by rwa [knot_eq])
  rw [bias,val_plus,val_times,E,slide_eq _ ht.1] at P
  have Q : (knot:ℝ) = 10^45*b₀ := by norm_num [knot,b₀]
  simp only [Jets.E,Jets.val,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_one,
    Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,Q] at P
  norm_num [Nat.factorial] at P
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp P]

theorem conv_zero {b x : ℝ} {f g : ℝ → ℝ} (F : Stationary.Piece b f)
    (G : Stationary.Piece b g) (p : 0 < b) (h : x ≤ b) : Jets.conv f g x = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with y
  change f y * g (x-y) = 0
  by_cases a : y ∈ Icc b 1
  · rw [G.off _ (show x-y ∉ Icc b 1 from fun e ↦ by linarith only [p,h,e.1,a.1]),mul_zero]
  rw [F.off _ a,zero_mul]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem ref_close {x : ℝ} (h : x ∈ Icc 0 u.b) :
    |u.zeta.val x - zRef x| ≤ 4e-12 ∧ |(tau u).val x - tRef x| ≤ 4e-12 := by
  obtain ⟨w,S⟩ := d.stationary
  have P := slope_entry S d.variation
  have H := primal_entry S
  have W := dual_entry S
  have Y := response_entry S d.variation
  have b := AtZero.start d
  have r := h.2.trans ((begin_bound d).2.trans (by norm_num : (0.1602:ℝ) ≤ 1))
  rw [Wide.zeta_eq d S ⟨h.1,r.trans (by norm_num)⟩,conv_zero W.actual P.actual b h.2,
    conv_zero Y.actual H.actual b h.2,add_zero,add_zero,tau_val,zRef,tRef,abs_le,abs_le]
  exact ⟨by constructor <;> linarith only [abs_le.mp (W.corr P r),abs_le.mp (Y.corr H r)],
    by constructor <;> linarith only [abs_le.mp (H.corr P r),abs_le.mp (P.corr H r)]⟩

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.test_bias
#check @Reserve.ref_close
#print axioms Reserve.test_bias
#print axioms Reserve.ref_close
