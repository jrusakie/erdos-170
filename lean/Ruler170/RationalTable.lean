module

public import Ruler170.MainChecks

/-!
# From rational tests to the stationary table

This is the interface to the continuous estimates. The hypotheses on
the trial itself are exclusively tests on arrays and finite lists with
rational entries.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section

namespace Ruler170.PolynomialTrial.Main.Core
open Stationary

variable {d : Main}

theorem left_start {t : ℝ} (ht : t ∈ Ico 0.160103 b₀) :
    t ∈ Icc ((0.160103 : ℚ) : ℝ) (bRef : ℝ) := by
  rw [cast_b,Rat.cast_ofScientific]
  exact ⟨ht.1,ht.2.le⟩

theorem hstart {t : ℝ} (ht : t ∈ Icc b₀ 0.160297) :
    t ∈ Icc (bRef : ℝ) ((0.160297 : ℚ) : ℝ) := by
  rwa [cast_b,Rat.cast_ofScientific]

theorem table (T : d.Core) (M : |mass a₀ d.h.F - centre| ≤ 2e-45) : Tables d.h.F d.v.F d.p.F := by
  refine {
    mesh := T.samples.promote T.hvalid
    primal := T.primal
    dual := T.dual
    slope := T.test_slope
    node := ?_
    near := ?_
    poly := ?_
    mass_test := M
    first := ?_
    transpose := ?_
    lower := fun t ht ↦ (T.vrange t ht).1
    height := T.vheight
    edge := ?_
    response := T.height
    origin := ?_
    direction := ?_
    left_h := ?_
    left_v := ?_
    left_p := ?_
    weight := ?_
  }
  · rw [← cast_b,Spline.rat]
    simpa only [Rat.cast_abs,Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr T.boundary
  · intro t ht
    simpa only [Spline.F,Rat.cast_ofScientific] using T.near.sound t (hstart ht)
  · simpa only [Rat.cast_ofScientific] using Spline.reference T.window
  · intro t ht
    have H := T.first.sound t (by simpa only [cast_b,Rat.cast_one] using ht)
    rwa [T.hvalid.first_eq,cast_a,Rat.cast_ofScientific] at H
  · intro t ht
    have H := T.transpose.sound t (by simpa only [cast_b,Rat.cast_one] using ht)
    rwa [T.vvalid.dual_eq,cast_a,Rat.cast_ofScientific] at H
  · intro t ht
    have H := T.edge.sound t (by simpa only [axis,Rat.cast_ofScientific] using ht)
    rw [T.vvalid.correlation,Rat.cast_ofScientific] at H
    exact (le_abs_self _).trans H
  · rw [← cast_b,Spline.rat]
    simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr T.origin
  · intro t ht
    simpa only [Spline.F,Rat.cast_ofScientific] using (T.direction.sound t (hstart ht)).1
  · intro t ht
    have H := T.leftH.sound t (left_start ht)
    rwa [T.lhs_eq,Rat.cast_ofScientific] at H
  · intro t ht
    have H := T.leftV.sound t (left_start ht)
    rwa [Main.leftV,Tape.run_sub,Tape.run,frozen_run,T.vvalid.both,Tape.run_num,
      Rat.cast_one,Rat.cast_ofScientific] at H
  · intro t ht
    have H := T.leftP.sound t (left_start ht)
    rwa [T.derivative_eq,frozen_run,Rat.cast_ofScientific] at H
  · rw [T.quadratic]
    have H := neg_le_neg ((Rat.cast_le (K := ℝ)).mpr T.weight)
    simpa only [Rat.cast_neg,Rat.cast_ofScientific,neg_neg] using H

theorem promote (T : d.Core) (M : |mass a₀ d.h.F - centre| ≤ 2e-45) : Series.Narrow d.h.F d.v.F d.p.F := by
  refine ⟨T.table M,?_,?_⟩
  · intro t ht
    have H := T.tip.sound t (by
      simpa only [cast_b,Rat.cast_add,Rat.cast_ofScientific] using ht)
    simpa only [Spline.F,Rat.cast_ofScientific] using H
  · intro t ht
    have ht' : t ∈ Icc (b₀-0.000001) b₀ := ⟨ht.1,ht.2.le⟩
    have H := T.before.sound t (by
      simpa only [cast_b,Rat.cast_sub,Rat.cast_ofScientific] using ht')
    rwa [T.lhs_eq,Rat.cast_ofScientific] at H

end Ruler170.PolynomialTrial.Main.Core

namespace Ruler170.PolynomialTrial.Main.Tests
open Stationary
variable {d : Main}

theorem close (T : d.Tests) : |Stationary.mass a₀ d.h.F - centre| ≤ 2e-45 := by
  rw [Stationary.mass,T.hvalid.integral T.areaH]
  simpa only [Rat.cast_abs,Rat.cast_add,Rat.cast_sub,cast_a,cast_mass,Rat.cast_ofScientific]
    using (Rat.cast_le (K := ℝ)).mpr T.mass

theorem table (T : d.Tests) : Tables d.h.F d.v.F d.p.F := T.toCore.table T.close

theorem promote (T : d.Tests) : Series.Narrow d.h.F d.v.F d.p.F := T.toCore.promote T.close

end Ruler170.PolynomialTrial.Main.Tests

#print axioms Ruler170.PolynomialTrial.Main.Tests.promote
