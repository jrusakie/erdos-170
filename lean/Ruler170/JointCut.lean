module

public import Ruler170.JointRegular

/-! Incremento de una función suave cortada por cada lado de un umbral móvil. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


def hit (a b z : ℝ) := if z ∈ Ioc a b then (1:ℝ) else 0

variable {F D : ℝ → ℝ} {a b z : ℝ}

theorem smooth_integral (c : Continuous D) (d : ∀ t, HasDerivAt F (D t) t) (h : a ≤ b) :
    (∫ x in Ioc a b, D x) = F b - F a := by
  rw [← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := F) (fun u _ ↦ d u) (c.intervalIntegrable _ _)]

theorem rise_cut (c : Continuous D) (d : ∀ t, HasDerivAt F (D t) t) (h : a ≤ b)
    (l : a ≠ z) (r : b ≠ z) :
    (Ioi z).indicator F b - (Ioi z).indicator F a =
    (∫ x in Ioc a b, (Ioi z).indicator D x) + hit a b z * F z := by
  rw [setIntegral_indicator measurableSet_Ioi,Ioc_inter_Ioi]
  rcases r.lt_or_gt with t|t
  · rw [indicator_of_notMem (not_lt.mpr t.le : b ∉ Ioi z),
      indicator_of_notMem (not_lt.mpr (h.trans t.le) : a ∉ Ioi z),
      Ioc_eq_empty_of_le (t.le.trans (le_max_right ..)),setIntegral_empty,hit,
      ite_eq_right (show z ∉ Ioc a b from fun u ↦ t.not_ge u.2)]
    ring
  rw [indicator_of_mem (show b ∈ Ioi z from t),smooth_integral c d (max_le h t.le)]
  rcases l.lt_or_gt with p|p
  · rw [max_eq_right p.le,indicator_of_notMem (not_lt.mpr p.le : a ∉ Ioi z),
      hit,ite_eq_left (show z ∈ Ioc a b from ⟨p,t.le⟩)]
    ring
  rw [max_eq_left p.le,indicator_of_mem (show a ∈ Ioi z from p),hit,
    ite_eq_right (show z ∉ Ioc a b from fun u ↦ p.not_ge u.1.le)]
  ring

theorem fall_cut (c : Continuous D) (d : ∀ t, HasDerivAt F (D t) t) (h : a ≤ b)
    (l : a ≠ z) (r : b ≠ z) :
    (Iic z).indicator F b - (Iic z).indicator F a =
    (∫ x in Ioc a b, (Iic z).indicator D x) - hit a b z * F z := by
  have E (G : ℝ → ℝ) (x : ℝ) : (Iic z).indicator G x = G x - (Ioi z).indicator G x := by
    rcases le_or_gt x z with v|v
    · simp [indicator, v, not_lt.mpr v]
    simp [indicator, v, v.not_ge]
  have I : IntegrableOn D (Ioc a b) := (c.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  simp_rw [E]
  rw [integral_sub I (I.indicator measurableSet_Ioi),smooth_integral c d h]
  linarith only [rise_cut c d h l r]

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @rise_cut
#check @fall_cut
#print axioms rise_cut
#print axioms fall_cut
