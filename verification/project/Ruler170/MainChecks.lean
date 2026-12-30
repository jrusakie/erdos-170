module

public import Ruler170.TrialMesh
public import Ruler170.RationalInverse

/-!
# Rational data for the main trial

The slope trial is independent of the two test functions. Its mixed
linear and quadratic terms have different signs and occur in different
identities. The strip to the left of the trial boundary uses frozen
endpoint values of the dual and of the slope.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section

namespace Ruler170.PolynomialTrial
open Stationary

structure Main where
  h : Spline
  v : Spline
  p : Spline
  samples : Samples
  areaH : ℚ
  areaP : ℚ
  formP : ℚ

namespace Main

def frozen (f : Spline) : Tape := .num (aRef * f.tape.atQ bRef)

def lhs (d : Main) : Tape := (d.h.cross d.h).sub (.num 1)

def leftV (d : Main) : Tape := ((frozen d.v).add (d.v.two d.h)).sub (.num 1)

def derivative (d : Main) (z : Tape) : Tape :=
  (z.add (d.h.cross d.p)).add (d.p.cross d.h)

def tangent (d : Main) : Tape := (d.derivative (d.p.tape.scale aRef)).add d.h.tape

def curve (d : Main) : Tape := d.p.tape.add (d.p.cross d.p)

structure Core (d : Main) : Prop where
  hvalid : d.h.Valid bRef
  vvalid : d.v.Valid bRef
  pvalid : d.p.Valid bRef
  samples : d.samples.Tests d.h
  boundary : |d.h.tape.atQ bRef| ≤ 3.115e-44
  near : d.h.tape.Small bRef 0.160297 0.000307
  window : (d.h.tape.sub refTape).Small 0 1 0.00044
  vbox : d.v.tape.Bounds bRef 1 0.16 1.3
  pbox : d.p.tape.Small bRef 1 5.283
  direction : d.p.tape.Bounds bRef 0.160297 5.28 5.283
  origin : 5.2829 ≤ d.p.tape.atQ bRef
  areaP : d.p.tape.Integral bRef 1 d.areaP
  slope : |1 + d.areaP + 7.02333e-40| ≤ 1e-45
  budget : d.p.tape.Budget bRef 1 2.43
  first : (d.h.first aRef).Small bRef 1 2.225e-44
  transpose : (d.h.dual aRef d.v).Small bRef 1 1e-32
  edge : (d.v.cross d.h).Small 0.160103 0.160297 0.899
  leftH : d.lhs.Small 0.160103 bRef 0.000181
  leftV : d.leftV.Small 0.160103 bRef 0.00012
  leftP : (d.derivative (frozen d.p)).Small 0.160103 bRef 0.00084
  linear : d.tangent.Small bRef 1 2.63e-43
  form : (d.v.tape.mul d.curve).Integral bRef 1 d.formP
  weight : d.formP ≤ -2.301
  tip : d.h.tape.Small bRef (bRef+0.000001) 0.000004
  before : d.lhs.Small (bRef-0.000001) bRef 0.000002

structure Tests (d : Main) : Prop extends Core d where
  areaH : d.h.tape.Integral bRef 1 d.areaH
  mass : |aRef + d.areaH - massRef| ≤ 2e-45

theorem frozen_run (f : Spline) (t : ℝ) : (frozen f).run t = a₀ * f.F b₀ := by
  rw [frozen,Tape.run_num,Rat.cast_mul,← Spline.rat,cast_a,cast_b]

namespace Core

variable {d : Main}

theorem primal (T : d.Core) : Piece b₀ d.h.F := by
  simpa only [cast_b] using T.hvalid.piece

theorem dual (T : d.Core) : Piece b₀ d.v.F := by
  simpa only [cast_b] using T.vvalid.piece

theorem direction_piece (T : d.Core) : Piece b₀ d.p.F := by
  simpa only [cast_b] using T.pvalid.piece

theorem height (T : d.Core) : ∀ t, |d.p.F t| ≤ 5.283 := by
  simpa only [Rat.cast_ofScientific] using T.pvalid.height (by norm_num) T.pbox

theorem vrange (T : d.Core) (t : ℝ) (ht : t ∈ Icc b₀ 1) : d.v.F t ∈ Icc 0.16 1.3 := by
  have H := T.vbox.sound t (by simpa only [cast_b,Rat.cast_one] using ht)
  simpa only [Spline.F,Rat.cast_ofScientific] using H

theorem vheight (T : d.Core) (t : ℝ) : |d.v.F t| ≤ 1.3 := by
  by_cases ht : t ∈ Icc b₀ 1
  · have H := T.vrange t ht
    rw [abs_of_nonneg (le_trans (by norm_num) H.1)]
    exact H.2
  rw [T.dual.off t ht,abs_zero]
  norm_num

theorem derivative_eq (T : d.Core) (z : Tape) (t : ℝ) :
    (d.derivative z).run t = z.run t + corr d.h.F d.p.F t + corr d.p.F d.h.F t := by
  rw [derivative,Tape.run,Tape.run,T.hvalid.correlation,T.pvalid.correlation]

theorem lhs_eq (T : d.Core) (t : ℝ) : d.lhs.run t = phi d.h.F t - 1 := by
  rw [lhs,Tape.run_sub,T.hvalid.auto,Tape.run_num,Rat.cast_one]

theorem test_slope (T : d.Core) : Tangent d.h.F d.p.F := by
  refine ⟨T.direction_piece,fun t ↦ (T.height t).trans (by norm_num),?_,?_,?_⟩
  · simpa only [size,Spline.F,Rat.cast_ofScientific] using T.budget.sound T.pvalid.domain
  · intro t ht
    have H := T.linear.sound t (by simpa only [cast_b,Rat.cast_one] using ht)
    rw [tangent,Tape.run,T.derivative_eq,Tape.run_scale,cast_a,Rat.cast_ofScientific] at H
    exact H
  · rw [T.pvalid.integral T.areaP]
    have K := Rat.cast_le (K := ℝ) |>.mpr T.slope
    simpa only [Rat.cast_abs,Rat.cast_add,Rat.cast_one,Rat.cast_ofScientific] using K

theorem quadratic (T : d.Core) : Stationary.form d.v.F d.p.F = d.formP := by
  have K := T.vvalid.weighted _ T.form
  have E (t : ℝ) : d.curve.run t = d.p.F t + corr d.p.F d.p.F t := by
    rw [curve,Tape.run,T.pvalid.correlation]
    rfl
  simp_rw [E,mul_add] at K
  rw [integral_add (T.dual.pair_int T.direction_piece.integrable)
    (T.dual.triple_int T.direction_piece T.direction_piece)] at K
  exact K

end Core
end Main
end Ruler170.PolynomialTrial

#print axioms Ruler170.PolynomialTrial.Main.Core.quadratic
#print axioms Ruler170.PolynomialTrial.Main.Core.test_slope
