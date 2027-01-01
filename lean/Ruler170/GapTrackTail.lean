module

public import Ruler170.GapTrack

/-! La primitiva trasladada y el término terminal en la misma escala entera de los productos. -/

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

def leading (f : Train) :=
  ((Track.start f).times (Track.start jump)).right (B-knot)

theorem leading_eq (F : Data) (t : ℝ) :
    valAt (leading (source F false false)) t = (Jets.S:ℝ) * partialRow F (b₀+t) := by
  change Jets.read (Jets.shift (B-knot) (primitive _)) (1+t) = _
  rw [Jets.read_shift,edge_sub (by decide : knot ≤ B),edge_end,knot_eq,
    show 1+t-(1-b₀)=b₀+t by ring,partialRow,evalT,mul_div_cancel₀ _ S_pos.ne']
  rfl

def beginZ (n : ℤ) := 161928485356*10^7 + 5895824831444*n

def leadR (n : ℤ) : Track :=
  ((leadD n).plus (timesInt (10^21 * beginZ n * Jets.S) (leading hPos))).plus
    (timesInt (10^14 * beginZ n * n * Jets.S) (leading pPos))

theorem leadR_eq (n : ℤ) (t : ℝ) :
    valAt (leadR n) t = (mag:ℝ)*positiveRow (coeff n) t := by
  rw [leadR,val_plus,val_plus,leadD_eq,val_times,val_times,
    ← hPos_eq,← pPos_eq,leading_eq,leading_eq,positiveRow,prefixMix,beginX,mag,beginZ]
  simp only [coeff,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  ring

def antiT (u v : Train) :=
  ((Track.start u).times (Track.start v)).times (Track.start jump)

theorem antiT_eq (F G : Data) (t : ℝ) :
    valAt (antiT (source F false false) (source G false false)) t =
      ((Jets.S*Jets.S:ℤ):ℝ)*anti F G (1+t) := by
  rw [anti,evalT,mul_div_cancel₀ _ (by rw [Int.cast_mul]; exact mul_ne_zero S_pos.ne' S_pos.ne')]
  rfl

def rampT := Track.start [(B,[0,Jets.S*Jets.S])]

theorem rampT_eq {t : ℝ} (h : 0 ≤ t) :
    valAt rampT t = ((Jets.S*Jets.S:ℤ):ℝ)*t := by
  change Jets.read [(B,[0,Jets.S*Jets.S])] (1+t) = _
  rw [read_cons,read_nil,add_zero,atom]
  simp only [edge_end,ite_eq_left (le_add_of_nonneg_right h),add_sub_cancel_left,E_eq,horner]
  push_cast
  ring

def tipZ (n : ℤ) := 1595912488647*10^7 - 2546936671418*n
def invZ (n : ℤ) := 1595912488647*n

def tailT (n : ℤ) :=
  let a := 100*tipZ n*tipZ n
  let c := 100*tipZ n*invZ n
  (((timesInt a rampT).plus (timesInt (-a) (antiT hPos vPos))).plus
    (timesInt c (antiT hPos yPos))).plus (timesInt (-c) (antiT pPos vPos))

theorem tailT_eq (n : ℤ) {t : ℝ} (h : 0 ≤ t) :
    valAt (tailT n) t = (mag:ℝ)*tailPrimitive (coeff n) t := by
  simp only [tailT,val_plus,val_times,rampT_eq h]
  rw [← hPos_eq,← pPos_eq,← vPos_eq,← yPos_eq,antiT_eq,antiT_eq,antiT_eq,
    tailPrimitive,tip,mag,tipZ,invZ,inverse,inverseSq]
  simp only [coeff,Int.cast_mul,Int.cast_sub,Int.cast_neg,Int.cast_pow,Int.cast_ofNat]
  ring

def fullN (n : ℤ) := (leadN n).plus (tailT n)

theorem fullN_eq (n : ℤ) {t : ℝ} (h : 0 ≤ t) :
    valAt (fullN n) t = (mag:ℝ)*negativeRow (coeff n) t := by
  rw [fullN,val_plus,leadN_eq,tailT_eq n h,negativeRow,mul_add]

end Curve

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.Curve.leadR_eq
#check @Gap.Curve.fullN_eq
#print axioms Gap.Curve.leadR_eq
#print axioms Gap.Curve.fullN_eq
