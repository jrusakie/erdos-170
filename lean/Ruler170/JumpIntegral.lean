module

public import Ruler170.TrialArea

/-!
# One pair of jumps

Take the inactive part of the first factor with a minus sign. Its
product with the second factor has support in a bounded interval for
every shift, including when both input polynomials are nonzero at
infinity. This avoids integrating divergent summands.
-/

@[expose] public section
open Polynomial MeasureTheory Set Filter
noncomputable section

namespace Ruler170.PolynomialTrial

/-- The outer variable is the integration variable. The inner variable
is the shift and remains in the coefficients during integration. -/
def mixed (p q : ℚ[X]) : (ℚ[X])[X] :=
  p.map C * (q.map C).comp (X + C X)

theorem mixed_eval (p q : ℚ[X]) (t x : ℝ) :
    (mixed p q).eval₂ (ev t) x = ev x p * ev (x+t) q := by
  rw [mixed,eval₂_mul,eval₂_comp,eval₂_add,eval₂_X,eval₂_C,ev_X,
    eval₂_map,eval₂_map]
  have K : (ev t).comp C = algebraMap ℚ ℝ := eval₂RingHom_comp_C _ _
  rw [K]
  rfl

def strip (B : (ℚ[X])[X]) (c d : ℚ) : ℚ[X] :=
  ∑ i ∈ B.support, B.coeff i *
    ((C c ^ (i+1) - (C d - X) ^ (i+1)) * C ((i+1 : ℚ)⁻¹))

theorem strip_eval (p q : ℚ[X]) (c d : ℚ) (t : ℝ) :
    (∫ x in ((d : ℝ)-t)..(c : ℝ), ev x p * ev (x+t) q) =
      ev t (strip (mixed p q) c d) := by
  simp_rw [← mixed_eval]
  rw [primitive_eval,strip,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_mul,map_sub,map_pow,ev_C,ev_X,div_eq_mul_inv]
  push_cast
  rfl

structure Jump where
  cut : Cut
  p : ℚ[X]

namespace Jump

def right (j : Jump) : Tape := .gate j.cut j.p

def left (j : Jump) (x : ℝ) : ℝ := if j.cut.onR x then 0 else -ev x j.p

theorem left_eq (j : Jump) (x : ℝ) : j.left x = j.right.run x - ev x j.p := by
  by_cases h : j.cut.onR x <;> simp [left,right,Tape.run,h]

def reflected (j : Jump) : Jump :=
  ⟨⟨-j.cut.x,!j.cut.closed⟩,-(j.p.comp (-X))⟩

theorem reflect_cut (j : Jump) (t : ℝ) :
    j.reflected.cut.onR t ↔ ¬j.cut.onR (-t) := by
  cases h : j.cut.closed <;> simp [reflected,Cut.onR,h] <;> constructor <;> intro H <;> linarith

theorem reflect_right (j : Jump) (t : ℝ) : j.reflected.right.run t = j.left (-t) := by
  by_cases h : j.cut.onR (-t)
  · simp only [right,Tape.run,reflect_cut,h,left,not_true_eq_false,ite_false,ite_true]
  · have H := (reflect_cut j t).mpr h
    simp only [right,Tape.run,H,left,ite_true,ite_eq_right h]
    simp [reflected,ev_comp]

def cross (j k : Jump) : Tape :=
  .gate ⟨k.cut.x - j.cut.x,false⟩ (-(strip (mixed j.p k.p) j.cut.x k.cut.x))

def prod (j k : Jump) (t x : ℝ) : ℝ := j.left x * k.right.run (x+t)

theorem localize (j k : Jump) (t : ℝ) :
    prod j k t =ᵐ[volume]
      (Ioc ((k.cut.x : ℝ)-t) (j.cut.x : ℝ)).indicator
        (fun x ↦ -(ev x j.p * ev (x+t) k.p)) := by
  filter_upwards [volume.ae_ne (j.cut.x : ℝ),volume.ae_ne ((k.cut.x : ℝ)-t)]
    with x hx hy
  rcases hx.lt_or_gt with h|h
  · rcases hy.lt_or_gt with e|e
    · have r : x + t < k.cut.x := by linarith
      have n : x ∉ Ioc ((k.cut.x : ℝ)-t) (j.cut.x : ℝ) := fun z ↦ (not_lt.mpr e.le) z.1
      simp [prod,right,Tape.run,Cut.below r,indicator_of_notMem n]
    · have r : k.cut.x < x + t := by linarith
      have m : x ∈ Ioc ((k.cut.x : ℝ)-t) (j.cut.x : ℝ) := ⟨e,h.le⟩
      simp [prod,left,right,Tape.run,Cut.below h,Cut.above r,indicator_of_mem m]
  · have n : x ∉ Ioc ((k.cut.x : ℝ)-t) (j.cut.x : ℝ) := fun z ↦ h.not_ge z.2
    simp [prod,left,Cut.above h,indicator_of_notMem n]

theorem integrable (j k : Jump) (t : ℝ) : Integrable (prod j k t) := by
  have H : Continuous (fun x ↦ -(ev x j.p * ev (x+t) k.p)) :=
    ((cont j.p).mul ((cont k.p).comp (continuous_id.add continuous_const))).neg
  exact (H.integrableOn_Icc.mono_set Ioc_subset_Icc_self |>.integrable_indicator
    measurableSet_Ioc).congr (localize j k t).symm

theorem integral (j k : Jump) (t : ℝ) :
    (∫ x, prod j k t x) = (cross j k).run t := by
  rw [integral_congr_ae (localize j k t),integral_indicator measurableSet_Ioc]
  simp only [cross,Tape.run,Cut.onR,Bool.false_eq_true,ite_false,Rat.cast_sub,map_neg]
  split
  next h =>
    have H : (k.cut.x : ℝ) - t ≤ j.cut.x := by linarith
    rw [← intervalIntegral.integral_of_le H,intervalIntegral.integral_neg,strip_eval]
  next h =>
    have H : (j.cut.x : ℝ) ≤ k.cut.x - t := by linarith
    rw [Ioc_eq_empty_of_le H,setIntegral_empty]

end Jump
end Ruler170.PolynomialTrial

#print axioms Ruler170.PolynomialTrial.Jump.integrable
#print axioms Ruler170.PolynomialTrial.Jump.integral
#print axioms Ruler170.PolynomialTrial.Jump.reflect_right
