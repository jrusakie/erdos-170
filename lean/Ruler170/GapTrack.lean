module

public import Ruler170.GapSamples

/-! La combinación entera de impulsos se puede verificar antes de extraer las listas de coeficientes. -/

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

def timesInt (k : ℤ) (u : Track) : Track where
  seq := Jets.scale k u.seq
  bits := u.bits.map fun z ↦ (z.1,k*z.2)
  cost := |k| *u.cost
  same := by
    rw [← u.same]
    simp [Jets.scale,tape,letter,Function.comp_def,pack_mul]
  norm := by
    have H (v : Train) : Jets.weight (Jets.scale k v) = |k| *Jets.weight v := by
      induction v with
      | nil => simp [Jets.weight,Jets.scale]
      | cons p v ih =>
        change Jets.weight ((p.1,Enclose.mul k p.2)::Jets.scale k v) = _
        rw [weight_cons,weight_cons,ih,mul_add,sumAbs_mul]
    rw [H]
    exact mul_le_mul_of_nonneg_left u.norm (abs_nonneg _)

def valAt (u : Track) (t : ℝ) := Jets.read u.seq (1+t)

theorem val_plus (u v : Track) (t : ℝ) :
    valAt (u.plus v) t = valAt u t + valAt v t := read_add _ _ _

theorem val_times (k : ℤ) (u : Track) (t : ℝ) :
    valAt (timesInt k u) t = k*valAt u t := read_scale _ _ _

def combo (r s : ℤ) (U V P Q : Train) : Track :=
  let mixT := fun u v ↦ (Track.start u).times (Track.start v)
  (((timesInt (10^40) (mixT U P)).plus (timesInt (s*10^33) (mixT U Q))).plus
    (timesInt (r*10^33) (mixT V P))).plus (timesInt (r*s*10^26) (mixT V Q))

def coeff (n : ℤ) : ℝ := n/10^7
def mag : ℤ := 10^40 * (Jets.S*Jets.S)

theorem combo_eq (r s : ℤ) (F G P Q : Data) (t : ℝ) :
    valAt (combo r s (source F true false) (source G true false)
      (source P false false) (source Q false false)) t =
      (mag:ℝ) * paired F G P Q (coeff r) (coeff s) t := by
  simp only [combo,val_plus,val_times]
  simp only [paired,cross4,approx,operation,evalT,coeff,
    mag,valAt,Track.times,Track.start,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  have z := S_pos
  field_simp

def leadD (n : ℤ) := combo (-n) n vNeg yNeg hPos pPos
def leadN (n : ℤ) := combo n (-n) hNeg pNeg vPos yPos

theorem leadD_eq (n : ℤ) (t : ℝ) :
    valAt (leadD n) t = (mag:ℝ)*headPlus (coeff n) t := by
  rw [leadD,← vNeg_eq,← yNeg_eq,← hPos_eq,← pPos_eq,combo_eq,
    show coeff (-n) = -coeff n by simp [coeff,neg_div]]
  rfl

theorem leadN_eq (n : ℤ) (t : ℝ) :
    valAt (leadN n) t = (mag:ℝ)*headMinus (coeff n) t := by
  rw [leadN,← hNeg_eq,← pNeg_eq,← vPos_eq,← yPos_eq,combo_eq,
    show coeff (-n) = -coeff n by simp [coeff,neg_div]]
  rfl

end Curve

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.Curve.combo_eq
#check @Gap.Curve.leadD_eq
#check @Gap.Curve.leadN_eq
#print axioms Gap.Curve.combo_eq
#print axioms Gap.Curve.leadD_eq
#print axioms Gap.Curve.leadN_eq
