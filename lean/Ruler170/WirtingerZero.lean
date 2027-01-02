module

public import Ruler170.WirtingerField
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dirichlet inequality and the limit in the frequency

The auxiliary field is regular at both endpoints throughout the
proof. The limit involves only two scalar integrals.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

variable {a b : ℝ} {U f : ℝ → ℝ}

theorem aux (h : a < b) (A : ContinuousOn U (Icc a b)) (B : ContinuousOn f (Icc a b))
    (d : ∀ x ∈ Ioo a b, HasDerivAt U (f x) x) (l : U a = 0) (r : U b = 0)
    {q : ℝ} (p : 0 ≤ q) (e : q < π/(b-a)) :
    q^2 * (∫ x in a..b, U x ^ 2) ≤ ∫ x in a..b, f x ^ 2 := by
  have E : ContinuousOn (field a b q) (Icc a b) :=
    fun x hx ↦ (derivative h p e hx).continuousAt.continuousWithinAt
  have C : ContinuousOn (correction a b q U f) (Icc a b) := by
    unfold correction
    exact (continuousOn_const.add (E.pow 2) |>.mul (A.pow 2)).add
      (E.mul ((continuousOn_const.mul A).mul B))
  have I : IntervalIntegrable (correction a b q U f) volume a b :=
    C.intervalIntegrable_of_Icc h.le
  have D := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.le (E.mul (A.pow 2))
    (fun x hx ↦ identity h p e (Ioo_subset_Icc_self hx) (d x hx)) I
  simp only [Pi.mul_apply,Pi.pow_apply,l,r,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero] at D
  have F := (B.pow 2).intervalIntegrable_of_Icc (μ := volume) h.le
  have G := (A.pow 2).intervalIntegrable_of_Icc (μ := volume) h.le
  have H := intervalIntegral.integral_mono_on h.le (G.const_mul (q^2)) (F.add I)
    (fun x _ ↦ inequality a b q x U f)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add F I,D,add_zero] at H
  exact H

theorem critical {q u v : ℝ} (p : 0 < q) (e : ∀ t, 0 ≤ t → t < q → t^2*u ≤ v) :
    q^2 * u ≤ v := by
  have h : Tendsto (fun t ↦ t^2*u) (𝓝[<] q) (𝓝 (q^2*u)) :=
    (continuousAt_id.pow 2 |>.mul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto h
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds p)] with t ht hu
  exact e t (le_of_lt hu) ht

theorem dirichlet (h : a < b) (A : ContinuousOn U (Icc a b)) (B : ContinuousOn f (Icc a b))
    (d : ∀ x ∈ Ioo a b, HasDerivAt U (f x) x) (l : U a = 0) (r : U b = 0) :
    (π/(b-a))^2 * (∫ x in a..b, U x ^ 2) ≤ ∫ x in a..b, f x ^ 2 :=
  critical (div_pos pi_pos (sub_pos.mpr h)) fun _ p e ↦ aux h A B d l r p e

end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.dirichlet
