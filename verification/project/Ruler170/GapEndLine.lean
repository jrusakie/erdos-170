module

public import Ruler170.GapShortSlope

/-! Cuerda exponencial y rampa local del borde derecho. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

open Stationary Stationary.Solution Enclose

theorem exp_secant {k c r x : ℝ} (p : 0 < r) (h : x ∈ Icc 0 r)
    (j : exp (k*r) ≤ 1+c*r) : exp (k*x) ≤ 1+c*x := by
  have a := div_nonneg h.1 p.le
  have b := sub_nonneg.mpr ((div_le_iff₀ p).mpr (by simpa using h.2) : x/r ≤ 1)
  have e := convexOn_exp.2 (mem_univ (k*r)) (mem_univ (0:ℝ)) a b (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,exp_zero,mul_zero,add_zero,
    show x/r*(k*r) = k*x by field_simp] at e
  exact e.trans ((add_le_add (mul_le_mul_of_nonneg_left j a) le_rfl).trans_eq
    (by field_simp; ring))

def fade (t x : ℝ) := 1 - 2.94 * wedge (1-t) t x

theorem exp_fade {x t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.1602) (hx : x ∈ Ioc (1-t) 1) :
    exp (4*(x-1)) ≤ fade t x := by
  have e : exp (-4*0.1602) ≤ 1 + -2.94*0.1602 :=
    ((exp_le_exp.mpr (by norm_num : (-4:ℝ)*0.1602 ≤ -4*0.16)).trans
      Wide.br1600.down.2).trans (by norm_num)
  rw [fade,wedge,max_eq_left ht.1,sub_add_cancel,indicator_of_mem hx]
  have z := exp_secant (by norm_num : (0:ℝ) < 0.1602)
    (show 1-x ∈ Icc (0:ℝ) 0.1602 from
      ⟨sub_nonneg.mpr hx.2,by linarith only [hx.1,ht.2]⟩) e
  rw [show 4*(x-1) = -4*(1-x) by ring]
  linarith only [z]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem end_upper {x z t : ℝ} (ht : t ∈ Icc 0 u.b) (hx : x ∈ Ioc (1-t) 1)
    (hz : z ≤ 0.11) :
    ((1/u.A) • u.panel - acting u.b u.shape).val (x-z) ≤
      0.017952 * exp (-4*z) * fade t x + 1.17 * wedge (1-t) z x := by
  change (1/u.A)*mask u.b (x-z)-mask u.b (x-z)*u.shape.val (x-z) ≤ _
  have f : 0 ≤ wedge (1-t) z x := wedge_nonneg _ _ _
  have g := exp_fade ⟨ht.1,ht.2.trans (begin_bound d).2⟩ hx
  by_cases h : x-z ∈ Icc u.b 1
  · rw [mask,indicator_of_mem h,mul_comm (1/u.A),← mul_sub]
    have m : Borel.weight u.b (x-z) * (1/u.A-u.shape.val 1) ≤
        0.017952 * exp (-4*z) * fade t x := by
      refine le_trans (mul_le_mul_of_nonneg_left (missing_one d) (weight_pos _ _).le) ?_
      have e : Borel.weight u.b (x-z) =
          Borel.weight u.b 1 * exp (4*(x-1)) * exp (-4*z) := by
        rw [Borel.weight,Borel.weight,mul_assoc (0.055:ℝ),← exp_add,
          mul_assoc (0.055:ℝ),← exp_add]
        congr 2
        ring
      rw [e]
      have h' := mul_le_mul_of_nonneg_right
        (mul_le_mul (weight_one d le_rfl) g (exp_pos _).le (by norm_num)) (exp_pos (-4*z)).le
      linarith only [h',mul_pos (exp_pos (-4*z)) ((exp_pos _).trans_le g)]
    rcases le_or_gt (x-z) (1-u.b) with j|j
    · have R := short_slope d ⟨h.1,j⟩ (by linarith only [ht.2,hx.1,hz])
      have l : u.shape.val 1 - u.shape.val (x-z) ≤ 1.4 * wedge (1-t) z x := by
        linarith only [R,wedge_above hx.1 z,ht.2]
      have T := (mul_le_mul_of_nonneg_left l (weight_pos u.b (x-z)).le).trans
        (mul_le_mul_of_nonneg_right (weight_flat d j) (by positivity))
      linarith only [T,m,f]
    · have a := flat d ⟨j,h.2⟩
      rw [← flat d (x := 1) ⟨by linarith only [(begin_bound d).1],le_rfl⟩] at a
      rw [a]
      exact m.trans (le_add_of_nonneg_right (by positivity))
  rw [mask,indicator_of_notMem h,mul_zero,zero_mul,sub_zero]
  have j := (exp_pos _).trans_le g
  positivity

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.exp_secant
#check @Gap.exp_fade
#check @Gap.end_upper
#print axioms Gap.exp_secant
#print axioms Gap.exp_fade
#print axioms Gap.end_upper
