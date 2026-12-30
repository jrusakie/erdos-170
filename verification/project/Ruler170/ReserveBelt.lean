module

public import Ruler170.ReserveSymSum

/-! Al trasladar una prueba soportada a partir de b contra σ solo interesa una franja. -/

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

theorem side_cap {f : ℝ → ℝ} {M t : ℝ} (h : |t| ≤ M)
    (e : ∀ s ∈ Icc (0:ℝ) M, f s = 0)
    (c : ℝ) (r : ∀ s ∈ Icc (0:ℝ) M, |f (-s)| ≤ c*s^2) :
    |f t + f (-t)| ≤ c*t^2 := by
  rcases le_total 0 t with p|p
  · have T : t ∈ Icc (0:ℝ) M := ⟨p,(le_abs_self t).trans h⟩
    rw [e _ T,zero_add]
    exact r _ T
  have T : -t ∈ Icc (0:ℝ) M := ⟨neg_nonneg.mpr p,(neg_le_abs t).trans h⟩
  rw [e _ T,add_zero]
  simpa only [neg_neg,neg_sq] using r _ T

theorem triangle_flat {a b : ℝ} (h : a ≤ b) (c : ℝ) :
    (∫ y in Icc a b, c*(b-y)) = c*(b-a)^2/2 := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id'.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul,integral_id]
  ring

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem sigma_slice_zero (f : Test) (e : ∀ x, x < u.b → f.val x = 0)
    {s : ℝ} (p : 0 ≤ s) : (Borel.slice u.S f).val s = 0 := by
  rw [← sigma_eq,left_eval]
  apply integral_eq_zero_of_ae
  filter_upwards with y
  change (sigma u).val y * f.val (y-s) = 0
  rcases le_or_gt u.b y with l|l
  · rw [sigma_right d l,zero_mul]
  rw [e _ (by linarith only [l,p]),mul_zero]

theorem sigma_slice {f : Test} (e : ∀ x, x < u.b → f.val x = 0)
    {s : ℝ} :
    (Borel.slice u.S f).val (-s) =
      ∫ y in Icc (u.b-s) u.b, (sigma u).val y * f.val (y+s) := by
  rw [← sigma_eq,left_eval]
  simp only [sub_neg_eq_add]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
  intro y hy
  rcases le_or_gt u.b y with l|l
  · rw [sigma_right d l,zero_mul]
  have r : y < u.b-s := lt_of_not_ge (fun j ↦ hy ⟨j,l.le⟩)
  rw [e _ (by linarith only [r]),mul_zero]

theorem sigma_band {f : Test} (e : ∀ x, x < u.b → f.val x = 0)
    {c : ℝ} (E : ∀ x ∈ Icc u.b 0.3202, |f.val x| ≤ c)
    {t : ℝ} (h : |t| ≤ 0.16) :
    |(Borel.slice u.S f).val t + (Borel.slice u.S f).val (-t)| ≤ 1.28*c*t^2 := by
  refine side_cap h (fun _ q ↦ sigma_slice_zero d f e q.1) _ ?_
  intro s q
  rw [sigma_slice d e,← norm_eq_abs]
  have I : IntegrableOn (fun y ↦ (2.56*c)*(u.b-y)) (Icc (u.b-s) u.b) :=
    (by fun_prop : Continuous (fun y ↦ (2.56*c)*(u.b-y))).integrableOn_Icc
  refine (norm_integral_le_of_norm_le I ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [norm_eq_abs,abs_mul,abs_of_nonneg (sigma_nn d _)]
    have l := begin_bound d
    refine (mul_le_mul (sigma_before d (by linarith only [l.1,q.2,hy.1]) hy.2)
      (E (y+s) ⟨by linarith only [hy.1],by linarith only [hy.2,q.2,l.2]⟩)
      (abs_nonneg _) (mul_nonneg (by norm_num) (sub_nonneg.mpr hy.2))).trans_eq ?_
    ring
  rw [triangle_flat (sub_le_self _ q.1)]
  ring

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.side_cap
#check @Reserve.sigma_slice
#check @Reserve.sigma_band
#print axioms Reserve.side_cap
#print axioms Reserve.sigma_slice
#print axioms Reserve.sigma_band
