module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# A nonsingular field on a closed interval

Work strictly below the critical frequency. This avoids endpoint
limits of a quotient at zeros of the primitive.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

def field (a b q x : ℝ) := q * tan (q*(x-(a+b)/2))

variable {a b q x : ℝ}

theorem finite (h : a < b) (p : 0 ≤ q) (e : q < π/(b-a)) (s : x ∈ Icc a b) :
    0 < cos (q*(x-(a+b)/2)) := by
  apply cos_pos_of_mem_Ioo
  have E := (lt_div_iff₀ (sub_pos.mpr h)).mp e
  constructor
  · linarith only [E,mul_le_mul_of_nonneg_left s.1 p]
  linarith only [E,mul_le_mul_of_nonneg_left s.2 p]

theorem derivative (h : a < b) (p : 0 ≤ q) (e : q < π/(b-a)) (s : x ∈ Icc a b) :
    HasDerivAt (field a b q) (q^2+field a b q x^2) x := by
  have l := (finite h p e s).ne'
  have r := ((hasDerivAt_tan l).comp x
    (((hasDerivAt_id' x).sub_const ((a+b)/2)).const_mul q)).const_mul q
  convert r using 1
  · rfl
  unfold field
  rw [← inv_one_add_tan_sq l,one_div,inv_inv]
  ring

def correction (a b q : ℝ) (U f : ℝ → ℝ) (x : ℝ) :=
  (q^2 + field a b q x ^ 2) * U x ^ 2 + field a b q x * (2 * U x * f x)

theorem identity {U f : ℝ → ℝ} (h : a < b) (p : 0 ≤ q) (e : q < π/(b-a))
    (s : x ∈ Icc a b) (d : HasDerivAt U (f x) x) :
    HasDerivAt (fun y ↦ field a b q y * U y^2) (correction a b q U f x) x := by
  have D : HasDerivAt (fun y ↦ U y ^ 2) (2 * U x * f x) x := by
    simp only [sq]
    convert d.mul d using 1
    ring
  exact (derivative h p e s).mul D

theorem inequality (a b q x : ℝ) (U f : ℝ → ℝ) :
    q^2 * U x ^ 2 ≤ f x ^ 2 + correction a b q U f x := by
  unfold correction
  linarith only [sq_nonneg (f x + field a b q x * U x)]

end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.identity
