module

public import Ruler170.WirtingerMesh

/-!
# Summing independent bounds for the regular part and the jumps

The quantities added are bounds for norms, before squaring.
Global control is useful for translations followed by restriction.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

structure Cost (g : ℝ → ℝ) (c w : ℝ) : Prop where
  signal : Signal g
  pos : 0 ≤ c
  estimate : Spectral.weight g ≤ c^2*w

namespace Cost
variable {g h : ℝ → ℝ} {a b w : ℝ}

theorem plus_cost (p : 0 ≤ w) (u : Cost g a w) (v : Cost h b w) :
    Cost (g+h) (a+b) w := by
  refine ⟨plus u.signal v.signal,add_nonneg u.pos v.pos,?_⟩
  have E := (schwarz u.signal v.signal).trans
    (mul_le_mul u.estimate v.estimate (nonnegative h) (mul_nonneg (sq_nonneg _) p))
  have L : dot g h ≤ a*b*w := le_of_sq_le_sq (by linarith only [E])
    (mul_nonneg (mul_nonneg u.pos v.pos) p)
  rw [← square,dot_add (plus u.signal v.signal) u.signal v.signal,symm _ g,
    symm _ h,dot_add u.signal u.signal v.signal,dot_add v.signal u.signal v.signal,
    square,square,symm h]
  linarith only [L,u.estimate,v.estimate]

theorem sum_cost {ι : Type} (p : 0 ≤ w) {s : Finset ι}
    {f : ι → ℝ → ℝ} {c : ι → ℝ} (u : ∀ i, Cost (f i) (c i) w) :
    Cost (∑ i ∈ s, f i) (∑ i ∈ s, c i) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact ⟨Frame.zero.signal,le_rfl,by simp [Spectral.weight]⟩
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact plus_cost p (u i) ih

theorem on_mesh (u : Cost g a w) : (∫ x in mesh, g x ^ 2) ≤ a^2*w :=
  (setIntegral_le_integral u.signal.regular.second (ae_of_all _ fun _ ↦ sq_nonneg _)).trans
    u.estimate

theorem apply {c : ℝ} (u : Cost g a w) (e : Derivative h g) (f : Frame h)
    (p : 0 ≤ w) (t : dx/π*a ≤ c) : rest h ≤ c^2*w := by
  refine (e.bound f).trans ((mul_le_mul_of_nonneg_left u.on_mesh (sq_nonneg _)).trans ?_)
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (div_nonneg dx_pos.le pi_pos.le) u.pos) t 2) p

end Cost
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Cost.apply
