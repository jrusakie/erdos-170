module

public import Ruler170.LawHeights

/-! Para varianzas pequeñas basta la masa unitaria de K, incluso sin densidad. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Law
open Wide.Kink


theorem power_top {k : Tilt} (p : Profiles k) {f : ℝ → ℝ} (s : Signal f) {a : ℝ}
    (j : ∀ x, |f x| ≤ a) : Shares.power (products p.N f) ≤ a * ∫ x, |f x| := by
  have E := integral_mono ((overlap_good s.first s.good).integrable k.K)
    (integrable_const _) (Wide.auto_top s)
  rw [integral_const,probReal_univ,one_smul] at E
  rw [plain_energy p s]
  apply E.trans
  rw [← integral_const_mul]
  refine integral_mono s.regular.second (s.first.abs.const_mul a) fun x ↦ ?_
  change f x ^ 2 ≤ a * |f x|
  rw [← sq_abs,sq]
  exact mul_le_mul_of_nonneg_right (j x) (abs_nonneg _)

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)
    {k : Tilt} (p : Profiles k)
include d

theorem jump_top (x : ℝ) : |(impulse u).val x| ≤ 1/2 := by
  have E : (∫ z, strip z x ∂u.law) ≤ ∫ _ : ℝ, (1:ℝ) ∂u.law := by
    refine integral_mono_of_nonneg (ae_of_all _ fun z ↦ strip_nn z x)
      (integrable_const _) (ae_of_all _ fun z ↦ ?_)
    change strip z x ≤ 1
    rw [strip,indicator]
    split <;> norm_num
  rw [← abs_impulse d,integral_const,smul_eq_mul,d.mass] at E
  linarith only [E]

theorem tiny (v : u.V ≤ 3.36e-9) : Limits p u := by
  have h : √(2*u.V) ≤ 0.000082 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num,by linarith only [v]⟩
  have b := power_top p (bump_signal d) (a := √(2*u.V)/2) (fun x ↦ by
    rw [abs_of_nonneg (bump_nonneg ..)]
    exact bump_le d _ _)
  simp_rw [abs_of_nonneg (bump_nonneg _ _ _),bump_area d] at b
  refine ⟨(power_top p (impulse_signal d) (jump_top d)).trans ?_,b.trans ?_⟩
  · linarith only [h,impulse_integral d]
  exact (mul_le_mul_of_nonneg_left v (div_nonneg (sqrt_nonneg _) (by norm_num))).trans
    (by linarith only [h])

def Ready (k : Tilt) (v : ℝ) : Prop := v ≤ 3.36e-9 ∨ Kernel k v

theorem limits (h : Ready k u.V) : Limits p u :=
  h.elim (tiny d p) (limits_of_kernel d p)

end Law

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Law.power_top
#check @Law.jump_top
#check @Law.tiny
#check @Law.limits
#print axioms Law.power_top
#print axioms Law.jump_top
#print axioms Law.tiny
#print axioms Law.limits
