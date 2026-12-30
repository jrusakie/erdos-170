module

public import Ruler170.StripGate

/-! Separación par e impar de la transformada y de sus dos primeros momentos. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter Finset
open scoped Topology
namespace Strip

def tone (p : Panel) (j k : ℕ) (x : ℝ) :=
  2*∫ t in (0:ℝ)..1, p.P t*t^k * trig j (x*t)

def osc (p : Panel) (k : ℕ) (x : ℝ) :=
  ∫ t in (-1:ℝ)..1, phase x t * ((p.P t*t^k:ℝ):ℂ)

def unit (j : ℕ) : ℂ := if j = 0 then 1 else -Complex.I

theorem phase_split (x t : ℝ) :
    phase x t = (cos (x*t):ℂ) - (sin (x*t):ℂ)*Complex.I := by
  rw [phase,Complex.exp_ofReal_mul_I,cos_neg,sin_neg,Complex.ofReal_neg]
  ring

theorem wave_pair {p : Panel} (e : p.Sound) {k j : ℕ} (a : j ≤ 1) (b : k % 2 = j)
    (x t : ℝ) :
    phase x (-t) * ((p.P (-t)*(-t)^k:ℝ):ℂ) + phase x t * ((p.P t*t^k:ℝ):ℂ) =
    unit j * ((2*(p.P t*t^k*trig j (x*t)):ℝ):ℂ) := by
  rw [phase_split,phase_split,mul_neg,cos_neg,sin_neg,e.even]
  interval_cases j
  · have E : Even k := Nat.even_iff.mpr b
    rw [E.neg_pow]
    simp only [unit,trig,ite_true]
    push_cast
    ring
  have E : Odd k := Nat.odd_iff.mpr b
  rw [E.neg_pow]
  simp only [unit,trig,show (1:ℕ) ≠ 0 by decide,ite_false]
  push_cast
  ring

theorem osc_tone {p : Panel} (e : p.Sound) {k j : ℕ} (a : j ≤ 1) (b : k % 2 = j)
    (x : ℝ) : osc p k x = unit j * (tone p j k x:ℂ) := by
  let f := fun t ↦ phase x t * ((p.P t*t^k:ℝ):ℂ)
  have C : Continuous f := by unfold f phase; have := p.P_cont; fun_prop
  have N : (∫ t in (-1:ℝ)..0, f t) = ∫ t in (0:ℝ)..1, f (-t) := by
    rw [intervalIntegral.integral_comp_neg,neg_zero]
  change (∫ t in (-1:ℝ)..1, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (C.intervalIntegrable (-1) 0) (C.intervalIntegrable 0 1),N,
    ← intervalIntegral.integral_add (f := fun t ↦ f (-t)) ((C.comp continuous_neg).intervalIntegrable _ _)
      (C.intervalIntegrable _ _)]
  simp only [f,wave_pair e a b,intervalIntegral.integral_const_mul]
  rw [tone,
    intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
    integral_complex_ofReal,integral_const_mul]

end Strip

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Strip.phase_split
#check @Ruler170.FinitePoly.Strip.osc_tone
#print axioms Ruler170.FinitePoly.Strip.phase_split
#print axioms Ruler170.FinitePoly.Strip.osc_tone
