module

public import Ruler170.ReserveGrowth

/-! Lectura de las dos combinaciones de las tablas racionales. -/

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

def topCorr (t : ℝ) := approx true forward dual (1+t)
def topRight (t : ℝ) := anti forward dual (1+t) - t
def topLeft (t : ℝ) := evalT (primitive (source dual true false)) Jets.S t
def topPair (t : ℝ) := -a₀^2*topCorr t + topRight t
def topJoint (t : ℝ) := 2*a₀^2*topCorr t - topRight t + a₀*topLeft t

theorem scalar_mix (t : ℝ) :
    valAt ((Track.start hNeg).times (Track.start vPos)) t = 1e180*topCorr t := by
  rw [← hNeg_eq,← vPos_eq,topCorr,approx,operation,evalT]
  change Jets.read _ _ = _
  rw [show (1e180:ℝ) = ((Jets.S*Jets.S:ℤ):ℝ) by norm_num [Jets.S],
    mul_div_cancel₀ _ (by rw [Int.cast_mul]; exact mul_ne_zero S_pos.ne' S_pos.ne')]
  rfl

theorem scalar_right {t : ℝ} (h : 0 ≤ t) :
    valAt ((antiT hPos vPos).plus (timesInt (-1) rampT)) t = 1e180*topRight t := by
  rw [val_plus,val_times,← hPos_eq,← vPos_eq,antiT_eq,rampT_eq h,topRight]
  norm_num [Jets.S]
  ring

theorem scalar_left (t : ℝ) :
    valAt (((Track.start vNeg).times (Track.start Gap.jump)).right B) t = 1e90*topLeft t := by
  rw [← vNeg_eq]
  change Jets.read (Jets.shift B (primitive (source dual true false))) (1+t) = _
  rw [Jets.read_shift,edge_end,add_sub_cancel_left,topLeft,evalT,
    show (1e90:ℝ) = (Jets.S:ℝ) by norm_num [Jets.S],mul_div_cancel₀ _ S_pos.ne']

theorem DP.base_value {t : ℝ} (h : 0 ≤ t) : valAt DP.base t = 1e290*topPair t := by
  change valAt ((timesInt (-39262852948876625102996280607030076332947007119702435271924370250032745670358056742588570756813800302360059041) ((Track.start hNeg).times (Track.start vPos))).plus
    (timesInt (100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) ((antiT hPos vPos).plus (timesInt (-1) rampT)))) t = _
  rw [val_plus,val_times,val_times,scalar_mix,scalar_right h,topPair]
  norm_num [a₀]
  ring

theorem DJ.base_value {t : ℝ} (h : 0 ≤ t) : valAt DJ.base t = 1e290*topJoint t := by
  change valAt (((timesInt (78525705897753250205992561214060152665894014239404870543848740500065491340716113485177141513627600604720118082) ((Track.start hNeg).times (Track.start vPos))).plus
    (timesInt (-100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) ((antiT hPos vPos).plus (timesInt (-1) rampT)))).plus
    (timesInt (62660077361009238625512363220770380079567272148000629290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (((Track.start vNeg).times (Track.start Gap.jump)).right B))) t = _
  simp only [val_plus,val_times,scalar_mix,scalar_right h,scalar_left,topJoint]
  norm_num [a₀]
  ring

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.scalar_mix
#check @Reserve.scalar_right
#check @Reserve.scalar_left
#check @Reserve.DP.base_value
#check @Reserve.DJ.base_value
#print axioms Reserve.scalar_mix
#print axioms Reserve.scalar_right
#print axioms Reserve.scalar_left
#print axioms Reserve.DP.base_value
#print axioms Reserve.DJ.base_value
