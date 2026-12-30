module

public import Ruler170.ShiftJump

/-! Mayoración integrada de la segunda diferencia por el coste de las dos franjas. -/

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

open Wide.Kink

variable {a b d : ℝ} {h w f : ℝ → ℝ} (S : Stationary.Solution a b h w)
    {c r s x z : ℝ}

include S

theorem pointwise (l : 0.16019 ≤ b) (F : Steps f c r s) (hc : 0 ≤ c)
    (hx : x ∈ Icc (0.05:ℝ) 1.11) (hz : z ∈ Icc (0:ℝ) 0.05) (y : ℝ) :
    |(f y-f (y+z)) * (h (y+(x+z))-h (y+x))| ≤
      8.2*z * |h (y+(x+z))-h (y+x)| + c * (stripeCost r x z y + stripeCost s x z y) := by
  have p := hz.1
  have outside : h (y+(x+z)) = h (y+x) →
      |(f y-f (y+z)) * (h (y+(x+z))-h (y+x))| ≤
      8.2*z * |h (y+(x+z))-h (y+x)| + c * (stripeCost r x z y + stripeCost s x z y) := by
    intro e
    rw [e,sub_self,mul_zero,abs_zero,mul_zero,zero_add]
    exact mul_nonneg hc (add_nonneg (stripe_nonneg _ _ _ p) (stripe_nonneg _ _ _ p))
  rcases le_or_gt (-1) y with L|L
  case inr =>
    apply outside
    rw [S.1.off _ (fun k ↦ by linarith only [k.1,L,l,hx.2,hz.2]),
      S.1.off _ (fun k ↦ by linarith only [k.1,L,l,hx.2])]
  rcases le_or_gt (y+z) 1 with R|R
  case inr =>
    apply outside
    rw [S.1.off _ (fun k ↦ by linarith only [k.2,R,hx.1]),
      S.1.off _ (fun k ↦ by linarith only [k.2,R,hx.1,hz.2])]
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_right (F y z p L R) (abs_nonneg _)).trans
  rw [add_mul]
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left (h_jump S x y p)
    (mul_nonneg hc (add_nonneg (slab_nonneg ..) (slab_nonneg ..)))).trans_eq
  simp only [stripeCost,overlap_eq]
  ring

theorem cost (l : 0.16019 ≤ b) (P : Piece d f) (F : Steps f c r s) (hc : 0 ≤ c)
    (hx : x ∈ Icc (0.05:ℝ) 1.11) (hz : z ∈ Icc (0:ℝ) 0.05) :
    |second (Stationary.corr f h) x z| ≤
      26.24*z^2 + c*(16.4*z^2 + 1.6*(tent (1-r) z x + tent (1-s) z x)) := by
  have p := hz.1
  have E : Integrable (fun y ↦ |h (y+(x+z))-h (y+x)|) :=
    ((S.1.integrable.comp_add_right (x+z)).sub (S.1.integrable.comp_add_right x)).abs
  have T : Integrable (fun y ↦ stripeCost r x z y + stripeCost s x z y) :=
    (stripe_int r x z).add (stripe_int s x z)
  rw [identity P S.1.piece x p,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((E.const_mul (8.2*z)).add (T.const_mul c))
    (ae_of_all _ fun y ↦ ?_)).trans ?_
  · rw [norm_eq_abs]
    exact pointwise S l F hc hx hz y
  simp only [Pi.add_apply]
  rw [integral_add (E.const_mul _) (T.const_mul _),integral_const_mul,integral_const_mul,
    integral_add (stripe_int ..) (stripe_int ..),stripe_eval _ _ p,stripe_eval _ _ p]
  have D := S.shift_size (le_add_of_nonneg_right (a := x) p)
  unfold Stationary.size at D
  rw [add_sub_cancel_left] at D
  linarith only [mul_le_mul_of_nonneg_left D (show 0 ≤ 8.2*z by positivity)]

theorem h_cost (l : 0.16019 ≤ b) (hx : x ∈ Icc (0.05:ℝ) 1.11) (hz : |z| ≤ 0.05) :
    |second (Stationary.corr h h) x z| ≤ 27*z^2 := by
  rw [← second_abs]
  have e := cost S l S.1.piece (h_steps S) le_rfl hx ⟨abs_nonneg z,hz⟩
  rw [zero_mul,add_zero,sq_abs] at e
  linarith only [e,sq_nonneg z]

theorem w_cost (l : 0.16019 ≤ b) (C : w b ≤ 0.162) (hx : x ∈ Icc (0.05:ℝ) 1.11)
    (hz : |z| ≤ 0.05) :
    |second (Stationary.corr S.seed.val h) x z| ≤ 30*z^2 + 0.26*tent (1-b) z x := by
  rw [← second_abs]
  have e := cost S l (seed_piece S) (seed_steps S C) (by norm_num) hx ⟨abs_nonneg z,hz⟩
  have g : tent (1- -b) |z| x = 0 := by
    apply Wide.Kink.outside
    rw [abs_abs]
    exact fun k ↦ by linarith only [k.1,l,hx.2,hz]
  rw [g,add_zero,sq_abs,show tent (1-b) |z| x = tent (1-b) z x by simp only [tent,abs_abs]] at e
  linarith only [e,sq_nonneg z,Wide.Kink.nonneg (1-b) z x]

end Shift

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Shift.cost
#check @Shift.h_cost
#check @Shift.w_cost
#print axioms Shift.cost
#print axioms Shift.h_cost
#print axioms Shift.w_cost
