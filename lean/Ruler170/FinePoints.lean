module

public import Ruler170.TrialFunctions
public import Ruler170.Hundred

/-!
# Reduction of the hundred-place trial to rational data

The two scalars, two jump lists and three integrals below are all
rational data. Neither a limiting density nor a solution of a linear
equation occurs in the tests.
-/

@[expose] public section
open MeasureTheory Set
noncomputable section

namespace Ruler170.PolynomialTrial
open Stationary

def atomQ : ℚ := 0.62660077361009238625512363220770380079579977094593
def boundaryQ : ℚ := 0.16019716051723549163002297770994088699587684208436
def midQ : ℚ :=
  1.5610178211032992034381358678503554035819193116616322848211588752847767704832974733100177208633419958372

theorem cast_mid : (midQ : ℝ) = mid103 := by norm_num [midQ,mid103,mass100]

theorem castLE {x y : ℚ} (h : x ≤ y) : (x : ℝ) ≤ y := by exact_mod_cast h

theorem castIcc {x l r : ℚ} (h : x ∈ Icc l r) : (x : ℝ) ∈ Icc (l : ℝ) r :=
  ⟨castLE h.1,castLE h.2⟩

theorem castOpen {x l r : ℚ} (h : l < x ∧ x < r) : (l : ℝ) < x ∧ (x : ℝ) < r := by
  exact_mod_cast h

structure Fine where
  u : ℚ
  s : ℚ
  g : Spline
  q : Spline
  areaG : ℚ
  inner : ℚ
  charge : ℚ

namespace Fine

/-- All the local tests use rational endpoints and rational coefficients. -/
structure Core (d : Fine) : Prop where
  axis : d.s ∈ Icc 0.160103 0.160297
  box : |d.u-0.6266| ≤ 0.001
  primal : d.g.Valid d.s
  dual : d.q.Valid d.s
  window : (d.g.tape.sub refTape).Small 0 1 0.001
  edge : |d.g.tape.atQ d.s| ≤ 1e-57
  size : d.q.tape.Small d.s 1 1.4
  first : (d.g.first d.u).Small d.s 1 1e-57
  second : (d.g.dual d.u d.q).Small d.s 1 1e-57
  mass : d.g.tape.Integral d.s 1 d.areaG
  moment : (d.q.tape.mul d.g.tape).Integral d.s 1 d.inner
  defect : |1-d.inner| ≤ 1e-57
  payment : (d.q.tape.mul (d.g.first d.u)).Integral d.s 1 d.charge

structure Tests (d : Fine) : Prop extends Core d where
  atom : atomQ + 1e-52 < d.u ∧ d.u < atomQ + 1e-50 - 1e-52
  boundary : boundaryQ + 1e-52 < d.s ∧ d.s < boundaryQ + 1e-50 - 1e-52
  result : |d.u + d.areaG - d.charge - midQ| ≤ 1e-104

variable {d : Fine}

theorem Core.coarse (h : d.Core) : Approximation d.u d.s d.g.F 1e-57 := by
  refine ⟨?_,?_,h.primal.piece,?_,?_,?_⟩
  · simpa only [Stationary.axis,Rat.cast_ofScientific] using castIcc h.axis
  · simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_ofScientific] using castLE h.box
  · simpa only [Rat.cast_ofScientific] using Spline.reference h.window
  · rw [Spline.rat]
    simpa only [Rat.cast_abs,Rat.cast_ofScientific] using castLE h.edge
  · intro t ht
    have H := h.first.sound t (by simpa only [Rat.cast_one] using ht)
    rwa [h.primal.first_eq,Rat.cast_ofScientific] at H

theorem Core.point (h : d.Core) : DualPoint d.u d.s d.g.F d.q.F 1e-57 := by
  refine ⟨h.coarse,h.dual.piece,?_,?_,?_⟩
  · simpa only [Rat.cast_ofScientific] using h.dual.height (by norm_num) h.size
  · intro t ht
    have H := h.second.sound t (by simpa only [Rat.cast_one] using ht)
    rwa [h.dual.dual_eq,Rat.cast_ofScientific] at H
  · have H : (∫ t, d.q.F t * d.g.F t) = (d.inner : ℝ) :=
      h.dual.weighted _ h.moment
    rw [Stationary.defect,H]
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_one,Rat.cast_ofScientific] using castLE h.defect

theorem Core.value (h : d.Core) :
    corrected d.u d.g.F d.q.F = ((d.u+d.areaG-d.charge : ℚ) : ℝ) := by
  have E := h.dual.weighted _ h.payment
  simp_rw [h.primal.first_eq] at E
  rw [corrected,Stationary.mass,h.primal.integral h.mass]
  unfold slackD
  rw [E,Rat.cast_sub,Rat.cast_add]

theorem Tests.promote (h : d.Tests) : Hundred d.u d.s d.g.F d.q.F := by
  refine ⟨h.toCore.point,?_,?_,?_⟩
  · simpa only [atom50,atomQ,Rat.cast_add,Rat.cast_sub,Rat.cast_ofScientific] using castOpen h.atom
  · simpa only [boundary50,boundaryQ,Rat.cast_add,Rat.cast_sub,Rat.cast_ofScientific] using
      castOpen h.boundary
  · rw [h.toCore.value,← cast_mid]
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_ofScientific] using castLE h.result

end Fine
end Ruler170.PolynomialTrial

#print axioms Ruler170.PolynomialTrial.Fine.Tests.promote
