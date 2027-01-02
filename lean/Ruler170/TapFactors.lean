module

public import Ruler170.TapOrbit

/-! Un único par de órbitas para las cinco exponenciales con sus escalas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

def Amplifies (V : ℤ) (v : ℝ) := |(V:ℝ) - scale * v| ≤ 10^20

def lagAmp (d : ℕ) :=
  if d ≤ 163 then 2^34 * orbit upSeed (163-d) else 2^34 * orbit downSeed (d-163)

def minusAmp (m : ℕ) := 2^33 * orbit upSeed m
def plusAmp (m : ℕ) := 2^35 * orbit downSeed m
def thetaAmp (i : ℕ) := 2^26 * orbit downSeed (2*i)
def etaAmp (i : ℕ) := 2^24 * orbit upSeed (2*i)

theorem Seed.amp {q : ℤ} {x : ℝ} {k n : ℕ} (a : Seed q x) (h : n < 2831) (w : k ≤ 35) :
    Amplifies (2^k * orbit q n) (2^k * exp (n*x)) := by
  have P := a.finite h
  have Q : (2:ℝ)^k ≤ 2^35 := pow_le_pow_right₀ (by norm_num) w
  rw [Amplifies,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mul_left_comm (scale:ℝ),← mul_sub,
    abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^k)]
  exact (mul_le_mul Q P (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem lag_amp (d : Cell) : Amplifies (lagAmp d.val) (lagScale d.val) := by
  rw [lagAmp,lagScale,delay]
  split
  · rename_i h
    rw [show -2*(((d.val:ℝ)-163)*dx) = ((163-d.val:ℕ):ℝ)*(2*dx) by
      rw [Nat.cast_sub h,Nat.cast_ofNat]; ring]
    exact up_ok.amp (by omega) (by decide)
  rename_i h
  rw [show -2*(((d.val:ℝ)-163)*dx) = ((d.val-163:ℕ):ℝ)*(-2*dx) by
    rw [Nat.cast_sub (le_of_not_ge h),Nat.cast_ofNat]; ring]
  exact down_ok.amp (by omega) (by decide)

theorem minus_amp {m : ℕ} (h : m < 2831) : Amplifies (minusAmp m) (minusScale m) := by
  rw [minusScale,show 2*(m:ℝ)*dx = m*(2*dx) by ring]
  exact up_ok.amp h (by decide)

theorem plus_amp {m : ℕ} (h : m < 2831) : Amplifies (plusAmp m) (plusScale m) := by
  rw [plusScale,show -2*(m:ℝ)*dx = m*(-2*dx) by ring]
  exact down_ok.amp h (by decide)

theorem theta_amp (i : Cell) : Amplifies (thetaAmp i.val) (2^26*rowTheta i) := by
  rw [rowTheta,show -4*(i.val:ℝ)*dx = ((2*i.val:ℕ):ℝ)*(-2*dx) by push_cast; ring]
  exact down_ok.amp (by omega) (by decide)

theorem eta_amp (i : Cell) : Amplifies (etaAmp i.val) (2^24*rowEta i) := by
  rw [rowEta,show 4*(i.val:ℝ)*dx = ((2*i.val:ℕ):ℝ)*(2*dx) by push_cast; ring]
  exact up_ok.amp (by omega) (by decide)

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.lag_amp
#check @Cubic.minus_amp
#check @Cubic.plus_amp
#check @Cubic.theta_amp
#check @Cubic.eta_amp
#print axioms Cubic.lag_amp
#print axioms Cubic.minus_amp
#print axioms Cubic.plus_amp
#print axioms Cubic.theta_amp
#print axioms Cubic.eta_amp
