module

public import Ruler170.WirtingerZero
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# An integral formulation of the derivative

Two primitives suffice for integration by parts, including with a
merely integrable derivative. No choice of its values at exceptional
points influences the conclusion.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

def prim (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ t in a..x, f t

def Changes (a b : ℝ) (f g : ℝ → ℝ) :=
  ∀ x ∈ Icc a b, f x - f a = prim a g x

variable {a b : ℝ} {f g : ℝ → ℝ}

theorem ac (I : IntervalIntegrable f volume a b) :
    AbsolutelyContinuousOnInterval (prim a f) a b :=
  I.absolutelyContinuousOnInterval_intervalIntegral (by simp)

theorem cont (h : a ≤ b) (I : IntervalIntegrable f volume a b) :
    ContinuousOn (prim a f) (Icc a b) := by
  rw [← uIcc_of_le h]
  exact (ac I).continuousOn

theorem Changes.continuous (E : Changes a b f g) (h : a ≤ b)
    (I : IntervalIntegrable g volume a b) : ContinuousOn f (Icc a b) :=
  ((cont h I).add (continuousOn_const (c := f a))).congr
    (fun x hx ↦ sub_eq_iff_eq_add.mp (E x hx))

theorem inside (e : ContinuousOn f (Icc a b))
    (x : ℝ) (p : x ∈ Ioo a b) : HasDerivAt (prim a f) (f x) x := by
  have E := e.mono (show Ioo a b ⊆ Icc a b from Ioo_subset_Icc_self)
  have I : IntervalIntegrable f volume a x :=
    (e.mono (Icc_subset_Icc_right p.2.le)).intervalIntegrable_of_Icc p.1.le
  exact intervalIntegral.integral_hasDerivAt_right I
    (E.stronglyMeasurableAtFilter isOpen_Ioo x p) (E.continuousAt (isOpen_Ioo.mem_nhds p))

theorem parts (I : IntervalIntegrable f volume a b) (J : IntervalIntegrable g volume a b)
    (z : prim a f b = 0) :
    (∫ x in a..b, prim a g x * f x) = -(∫ x in a..b, g x * prim a f x) := by
  have e := (ac J).integral_mul_deriv_eq_deriv_mul (ac I)
  have A : prim a f a = 0 := by simp [prim]
  rw [z,A,mul_zero,mul_zero,sub_zero,zero_sub] at e
  have E : (∫ x in a..b, prim a g x * deriv (prim a f) x) =
      (∫ x in a..b, prim a g x * f x) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [I.ae_hasDerivAt_integral] with x hx m
    rw [show deriv (prim a f) x = f x from (hx (uIoc_subset_uIcc m) a (by simp)).deriv]
  have F : (∫ x in a..b, deriv (prim a g) x * prim a f x) =
      (∫ x in a..b, g x * prim a f x) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [J.ae_hasDerivAt_integral] with x hx m
    rw [show deriv (prim a g) x = g x from (hx (uIoc_subset_uIcc m) a (by simp)).deriv]
  rwa [E,F] at e

end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.parts
