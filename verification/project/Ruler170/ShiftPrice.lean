module

public import Ruler170.ShiftMean

/-! Cálculo del precio de la rampa tras el promedio y contracción de la pareja. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes Stationary Stationary.Solution
namespace Shift

open Wide Wide.Kink Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

def budget (k c v : ℝ) :=
  1.06*(k*v)^2+(2*k*v*c+c^2*(√(2*v)/2))*v

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem bound (f : Test) {k c w C : ℝ} (p : 0 ≤ k) (q : 0 ≤ c)
    (h : ∀ x ∈ Icc (0.05:ℝ) 1.11, |f.val x| ≤ k*u.V + c*bump u (1-u.b) x)
    (e : ∀ x ∈ Ioc (0.05:ℝ) 1.11, exp (w*x) ≤ C) :
    Wide.weighted f w ≤ budget k c u.V * C := by
  have n := Gap.law_pos d
  let r := 2*k*u.V*c+c^2*(√(2*u.V)/2)
  have l : 0 ≤ r := by unfold r; positivity
  have t := (exp_pos _).le.trans (e 1 ⟨by norm_num,by norm_num⟩)
  have i := (bump_int d (1-u.b) 0.05 1.11).const_mul r
  have j := (integrable_const ((k*u.V)^2)).add i
  rw [Wide.weighted,intervalIntegral.integral_of_le (by norm_num : (0.05:ℝ) ≤ 1.11)]
  refine le_trans (b := ∫ x in Ioc (0.05:ℝ) 1.11, ((k*u.V)^2 + r*bump u (1-u.b) x)*C) ?_ ?_
  · refine integral_mono_ae (Wide.flux_int _ _ _ _).1 (j.mul_const C) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    apply (mul_le_mul_of_nonneg_left (e x hx) (sq_nonneg _)).trans
    apply mul_le_mul_of_nonneg_right _ t
    rw [← sq_abs]
    apply (pow_le_pow_left₀ (abs_nonneg _) (h x ⟨hx.1.le,hx.2⟩) 2).trans
    dsimp only [r]
    linarith only [mul_le_mul_of_nonneg_left (bump_le d (1-u.b) x)
      (mul_nonneg (sq_nonneg c) (bump_nonneg u (1-u.b) x))]
  rw [integral_mul_const,integral_add (integrable_const _) i,setIntegral_const,
    Real.volume_real_Ioc_of_le (by norm_num),smul_eq_mul,integral_const_mul,
    show (1.11:ℝ)-0.05 = 1.06 by norm_num]
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (bump_mass d _ _ _) l)) t

theorem price {k : Tilt} (p : Profiles k) (ev : p.Even) (L : Light k) :
    Shares.power (contours p u.b u.loL u.hiL) ≤
      46000*u.V^2 + 1.2*√(2*u.V)*u.V := by
  obtain ⟨l,r⟩ := begin_bound d
  apply (Wide.pair_bound (α := 5/4) (γ := 5) p (by linarith only [l]) ev
    (by norm_num) (by norm_num) (by norm_num) L u.loL u.hiL).trans
  have E : Wide.weighted u.loL (-4) ≤ budget 30 0.26 u.V * 0.818732 := by
    refine bound d _ (by norm_num) (by norm_num) (fun _ hx ↦ low d hx) (fun t ht ↦ ?_)
    exact (exp_le_exp.mpr (by linarith only [ht.1] : -4*t ≤ -4*0.05)).trans br500.down.2
  have F : Wide.weighted u.hiL 4 ≤ budget 27 0 u.V * 103.56 := by
    refine bound d _ (by norm_num) le_rfl (fun x hx ↦ ?_) (fun t ht ↦ ?_)
    · rw [zero_mul,add_zero]
      exact high d hx
    exact (exp_le_exp.mpr (by linarith only [ht.2] : 4*t ≤ 4*1.16)).trans br11600.up.2
  unfold budget at E F
  linarith only [E,F,Wide.left_price r u.loL,Wide.right_price l u.hiL,sq_nonneg u.V,
    mul_nonneg (sqrt_nonneg (2*u.V)) (Gap.law_pos d)]

end Shift

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Shift.bound
#check @Shift.price
#print axioms Shift.bound
#print axioms Shift.price
