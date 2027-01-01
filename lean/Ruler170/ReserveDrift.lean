module

public import Ruler170.ReservePatch

/-! El resto tras quitar el salto se paga en el triángulo de anchura s. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Reserve
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact



open Gap

def swing (u : Front) := lowWave u - (3.856257:ℝ) • prob u

def hill (a s x : ℝ) := (4.1*(x-a))*(9.1573*(a+s-x))

theorem hill_area (a : ℝ) {s : ℝ} (p : s ∈ Icc (0:ℝ) 0.11) :
    (∫ x in Icc a (a+s), hill a s x) ≤ 0.69*s^2 := by
  let G (x : ℝ) := (4.1*9.1573)*((s/2)*(x-a)^2-(1/3:ℝ)*(x-a)^3)
  have D (x : ℝ) : HasDerivAt G (hill a s x) x := by
    have H := (hasDerivAt_id' x).sub_const a
    unfold G
    convert ((((H.pow 2).const_mul (s/2)).sub
      ((H.pow 3).const_mul (1/3:ℝ))).const_mul (4.1*9.1573)) using 1
    unfold hill
    ring
  have C : Continuous (hill a s) := by unfold hill; fun_prop
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (le_add_of_nonneg_right p.1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ D x)
      (C.intervalIntegrable _ _)]
  unfold G
  linarith only [mul_le_mul_of_nonneg_left p.2 (sq_nonneg s),sq_nonneg s]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem swing_point {s : ℝ} (h : |s| ≤ 0.11) (x : ℝ) :
    u.h x * (swing u).val (x-s) ≤ (Icc u.b (u.b+s)).indicator (hill u.b s) x := by
  obtain ⟨_,Q⟩ := d.stationary
  have j := abs_le.mp h
  by_cases a : x ∈ Icc u.b 1
  · have E := (wave_band d (x := x-s) ⟨by linarith only [a.1,j.2],
      by linarith only [a.2,j.1]⟩).2.1
    rw [swing,sub_val,scale_val]
    rcases le_or_gt x (u.b+s) with p|p
    · have R := (ramp_wide d).band x ⟨a.1,by linarith only [p,j.2]⟩
      rw [indicator_of_mem (show x ∈ Icc u.b (u.b+s) from ⟨a.1,p⟩),hill]
      rw [max_eq_left (by linarith only [p])] at E
      refine (mul_le_mul_of_nonneg_left (show (lowWave u).val (x-s) - 3.856257*(prob u).val (x-s) ≤ 9.1573*(u.b+s-x) from
        by linarith only [E]) (Q.1.nonneg x)).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith only [R.2])
        (mul_nonneg (by norm_num) (sub_nonneg.mpr p))
    rw [indicator_of_notMem (show x ∉ Icc u.b (u.b+s) from fun e ↦ p.not_ge e.2)]
    rw [max_eq_right (by linarith only [p])] at E
    exact mul_nonpos_of_nonneg_of_nonpos (Q.1.nonneg x) (by linarith only [E])
  rw [u.primal.off x a,zero_mul,indicator_of_notMem (show x ∉ Icc u.b (u.b+s) from fun e ↦
    a ⟨e.1,by linarith only [e.2,j.2,(begin_bound d).2]⟩)]

theorem swing_side {s : ℝ} (h : s ∈ Icc (0:ℝ) 0.11) :
    (Borel.slice u.H (swing u)).val s ≤ 0.69*s^2 ∧
    (Borel.slice u.H (swing u)).val (-s) ≤ 0 := by
  have F (t : ℝ) (q : |t| ≤ 0.11) : (Borel.slice u.H (swing u)).val t ≤
      ∫ x in Icc u.b (u.b+t), hill u.b t x := by
    have I : Continuous (hill u.b t) := by unfold hill; fun_prop
    rw [Front.H,left_eval,← integral_indicator measurableSet_Icc]
    exact integral_mono (left_int u.primal.integrable _ _)
      (I.integrableOn_Icc.integrable_indicator measurableSet_Icc) (swing_point d q)
  have a : |s| ≤ 0.11 := by rw [abs_of_nonneg h.1]; exact h.2
  refine ⟨(F s a).trans (hill_area _ h), (F (-s) (by rwa [abs_neg])).trans_eq ?_⟩
  rw [integral_Icc_eq_integral_Ioc,Ioc_eq_empty_of_le (by linarith only [h.1]),setIntegral_empty]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.hill_area
#check @Reserve.swing_point
#check @Reserve.swing_side
#print axioms Reserve.hill_area
#print axioms Reserve.swing_point
#print axioms Reserve.swing_side
