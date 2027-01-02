module

public import Ruler170.ReserveDilation

/-! El pico de la segunda diferencia se paga lejos del salto de h. -/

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


variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem third_point {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.01) (x : ℝ) :
    |(u.h (x+t)-u.h x)*Shift.second (right u.H u.W).val x t| ≤
      30*t^2*|u.h (x+t)-u.h x| + 2.132*t*tent (1-u.b) t x := by
  have B := begin_bound d
  have p := ht.1
  have a := Wide.Kink.nonneg (1-u.b) t x
  by_cases h : x ∈ Icc (0.05:ℝ) 1.11
  · have C := Shift.left_second d h (z := t) (by rw [abs_of_nonneg p]; linarith only [ht.2])
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left C (abs_nonneg _)).trans
    by_cases v : x+t ≤ 1
    · obtain ⟨w,S⟩ := d.stationary
      have E := Shift.h_left S (le_add_of_nonneg_right p) v
      rw [add_sub_cancel_left] at E
      linarith only [mul_le_mul_of_nonneg_right E a]
    rw [Wide.Kink.outside _ _ _ (by
      rw [abs_of_nonneg p]
      intro h
      linarith only [h.2,B.1,ht.2,v])]
    exact le_of_eq (by ring)
  have f : u.h x = 0 := u.primal.off _ (fun j ↦ h ⟨by linarith only [j.1,B.1],
    by linarith only [j.2]⟩)
  have g : u.h (x+t) = 0 := u.primal.off _ (fun j ↦ h ⟨by linarith only [j.1,B.1,ht.2],
    by linarith only [j.2,p]⟩)
  rw [g,f,sub_zero,zero_mul,abs_zero,mul_zero,zero_add]
  exact mul_nonneg (by positivity) a

theorem pair_third {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.01) :
    |(delta u (pair u)).val (2*t) - 4*(delta u (pair u)).val t| ≤ 99*t^3 := by
  have D : Integrable (fun x ↦ u.h (x+t)-u.h x) :=
    (u.primal.integrable.comp_add_right t).sub u.primal.integrable
  have R := D.abs.const_mul (30*t^2)
  have K := (Wide.Kink.integrable (1-u.b) t).const_mul (2.132*t)
  rw [pair_double (extended d),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (R.add K)
    (ae_of_all _ (fun x ↦ ?_))).trans ?_
  · rw [norm_eq_abs]
    exact third_point d ht x
  simp only [Pi.add_apply]
  rw [integral_add R K,integral_const_mul,integral_const_mul,Wide.Kink.area]
  obtain ⟨w,S⟩ := d.stationary
  have E := S.shift_size ht.1
  simp only [Stationary.size,add_zero,sub_zero] at E
  linarith only [mul_le_mul_of_nonneg_left E (sq_nonneg t),pow_nonneg ht.1 3]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.third_point
#check @Reserve.pair_third
#print axioms Reserve.third_point
#print axioms Reserve.pair_third
