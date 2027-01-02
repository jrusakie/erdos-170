module

public import Ruler170.TraceVariationAccuracy

/-!
# A quantitative increase of the adjoint near b

The left strip is half open at b, where w need not vanish. The
right strip contains the jump of h. The middle term is a difference
of two translates of the same integrable function.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section

namespace Ruler170.Stationary.Solution

def leftStrip (l u c : ℝ) : ℝ → ℝ := (Ico l u).indicator (fun _ ↦ c)

theorem leftStrip_int (l u c : ℝ) : Integrable (leftStrip l u c) :=
  (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const measure_Ico_lt_top.ne)

theorem leftStrip_eval {l u : ℝ} (e : l ≤ u) (c : ℝ) :
    (∫ t, leftStrip l u c t) = (u-l)*c := by
  rw [leftStrip,integral_indicator measurableSet_Ico,setIntegral_const,volume_real_Ico_of_le e,
    smul_eq_mul]

variable {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w)
include S

theorem order_point {x y : ℝ} (l : b ≤ x) (e : x ≤ y) (r : y ≤ b+0.11) (t : ℝ) :
    w t*h (t+y) - w t*h (t+x) ≤
      1.35*((Ici (b+x)).indicator h (t+y) - (Ici (b+x)).indicator h (t+x))
        - leftStrip (b+x-y) b 0.675 t + strip (1-y) (1-x) 0.30 t := by
  have B := axis_bounds S.1.start
  have N := strip_pos (l := 1-y) (u := 1-x) (show (0:ℝ) ≤ 0.30 by norm_num) t
  rcases lt_or_ge t b with k|k
  · rw [S.2.1.off _ (fun u ↦ k.not_ge u.1),
      indicator_of_notMem (show t+x ∉ Ici (b+x) from (add_lt_add_left k x).not_ge),
      leftStrip]
    rcases lt_or_ge (t+y) (b+x) with q|q
    · rw [indicator_of_notMem (show t+y ∉ Ici (b+x) from q.not_ge),
        indicator_of_notMem (show t ∉ Ico (b+x-y) b from fun u ↦ by linarith only [q,u.1])]
      linarith only [N]
    rw [indicator_of_mem (show t+y ∈ Ici (b+x) from q),
      indicator_of_mem (show t ∈ Ico (b+x-y) b from ⟨by linarith only [q],k⟩)]
    have H := S.h_after (t := t+y) (by linarith only [q,l,B.1]) (by linarith only [k,r,B.2])
    linarith only [N,H]
  rw [leftStrip,indicator_of_notMem (show t ∉ Ico (b+x-y) b from fun u ↦ k.not_gt u.2),
    indicator_of_mem (show t+y ∈ Ici (b+x) from add_le_add k e),
    indicator_of_mem (show t+x ∈ Ici (b+x) from add_le_add_left k x),sub_zero,← mul_sub]
  rcases le_or_gt (t+y) 1 with q|q
  · have H := S.1.monotone (show t+x ∈ Iic 1 from (add_le_add_right e t).trans q) q
      (add_le_add_right e t)
    exact (mul_le_mul_of_nonneg_right (S.w_box t).2 (sub_nonneg.mpr H)).trans
      (le_add_of_nonneg_right N)
  rw [S.1.off _ (fun u ↦ q.not_ge u.2)]
  rcases le_or_gt (t+x) 1 with m|m
  · rw [strip,indicator_of_mem (show t ∈ Icc (1-y) (1-x) from
      ⟨by linarith only [q],by linarith only [m]⟩)]
    have W := S.w_strip (t := t) ⟨by linarith only [q,r,B.2],by linarith only [m,l,B.1]⟩
    have H := mul_le_mul_of_nonneg_right W (S.1.nonneg (t+x))
    linarith only [H,S.h_top (t+x)]
  rw [S.1.off _ (fun u ↦ m.not_ge u.2),sub_zero,mul_zero,mul_zero,zero_add]
  exact N

theorem order_corr {x y : ℝ} (l : b ≤ x) (e : x ≤ y) (r : y ≤ b+0.11) :
    corr w h y - corr w h x ≤ -0.375*(y-x) := by
  let g := (Ici (b+x)).indicator h
  have G : Integrable g := S.1.integrable.indicator measurableSet_Ici
  have Y := G.comp_add_right y
  have X := G.comp_add_right x
  have D : Integrable (fun t ↦ 1.35*(g (t+y)-g (t+x))) := (Y.sub X).const_mul _
  have L := leftStrip_int (b+x-y) b 0.675
  have R := strip_int (1-y) (1-x) 0.30
  have A := S.2.1.piece.product S.1.integrable y
  have F := S.2.1.piece.product S.1.integrable x
  have M := integral_mono (A.sub F) ((D.sub L).add R) (S.order_point l e r)
  rw [integral_sub' A F,integral_add' (D.sub L) R,integral_sub' D L,integral_const_mul,
    integral_sub Y X,integral_add_right_eq_self,integral_add_right_eq_self,
    leftStrip_eval (show b+x-y ≤ b by linarith only [e]),strip_eval (sub_le_sub_left e 1)] at M
  unfold corr
  linarith only [M]

theorem w_rise {x y : ℝ} (l : b ≤ x) (e : x ≤ y) (r : y ≤ b+0.11) :
    0.375*(y-x) ≤ a*(w y-w x) := by
  have B := axis_bounds S.1.start
  have u : y < 2*b := by linarith only [B.1,r]
  have z : y ≤ 1 := by linarith only [B.2,r]
  have X : a*w x + symm w h x = 1 := S.2.1.eqn _ ⟨l,e.trans z⟩
  have Y : a*w y + symm w h y = 1 := S.2.1.eqn _ ⟨l.trans e,z⟩
  rw [S.symm_front S.2.1.piece (e.trans_lt u)] at X
  rw [S.symm_front S.2.1.piece u] at Y
  linarith only [X,Y,S.order_corr l e r]

theorem extension_order : MonotoneOn S.extension.val (Icc b (b+0.11)) := by
  intro x hx y hy e
  have p := S.1.start_pos.le.trans hx.1
  have t : y ≤ 1 := by linarith only [hy.2,(axis_bounds S.1.start).2]
  rw [S.extension_agrees x (by rw [abs_of_nonneg p]; exact e.trans t),
    S.extension_agrees y (by rw [abs_of_nonneg (p.trans e)]; exact t),
    abs_of_nonneg p,abs_of_nonneg (p.trans e)]
  have L := S.w_rise hx.1 e hy.2
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((mul_nonneg (by norm_num) (sub_nonneg.mpr e)).trans L) S.1.atom_pos)

end Ruler170.Stationary.Solution
open Ruler170.Stationary.Solution
#check @extension_order
#print axioms order_corr
#print axioms w_rise
#print axioms extension_order
