module

public import Ruler170.JetVResidual

/-!
# Correlation at the left boundary of the adjoint equation

Before twice the common lower endpoint there is no contribution from
the ordinary convolution. The direct term uses the right-hand value
on the entire part of the axis to the left of the first knot.
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary

theorem conv_below {f g : ℝ → ℝ} {b t : ℝ}
    (F : Piece b f) (G : Piece b g) (ht : t < 2*b) : conv f g t = 0 := by
  have E : (fun x ↦ f x * g (t-x)) = fun _ ↦ (0:ℝ) := by
    funext x
    rcases lt_or_ge x b with a|a
    · rw [F.off x (fun p ↦ a.not_ge p.1),zero_mul]
    have l : t-x < b := by linarith only [ht,a]
    rw [G.off (t-x) (fun p ↦ l.not_ge p.1),mul_zero]
  rw [conv,E,integral_zero]

theorem v_cut : dual.check knot rightK ⟨161800,1300000⟩ 3 = true := by decide +kernel

theorem v_lower (x : ℝ) (h : x ∈ Icc b₀ 0.160297) : 0.1618 ≤ dual.val x := by
  have R : edge rightK = 0.160297 := by norm_num [edge,rightK,B]
  have L := (from_box (Data.cert dual_ok v_cut x ⟨h.1,h.2.trans (by norm_num)⟩
    (by rwa [knot_eq,R]))).1
  norm_num at L
  linarith only [L]

theorem v_edge (t : ℝ) (h : t ∈ axis) : corr dual.val seed.val t ≤ 0.899 := by
  have u : t ≤ 1 := h.2.trans (by norm_num)
  have k : t < 2*b₀ := h.2.trans_lt (by norm_num [b₀])
  have D : a₀ * dual.val (max b₀ t) + symm dual.val seed.val t - 1 ≤ 0.00012 := by
    rcases lt_or_ge t b₀ with a|a
    · rw [max_eq_left a.le]
      exact (abs_le.mp (v_left t ⟨h.1,a⟩)).2
    rw [max_eq_right a]
    exact (abs_le.mp (v_transpose t ⟨a,u⟩)).2.trans (by norm_num)
  rw [symm_eq t (u.trans (by norm_num)),conv_below v_piece h_piece k,zero_add] at D
  have L := v_lower (max b₀ t) ⟨le_max_left _ _,max_le centre_mem.2 h.2⟩
  have P := mul_le_mul_of_nonneg_left L (show 0 ≤ a₀ by norm_num [a₀])
  calc
    corr dual.val seed.val t ≤ 1 + 0.00012 - a₀ * 0.1618 := by linarith only [D,P]
    _ ≤ 0.899 := by norm_num [a₀]

end Ruler170.Jets
#print axioms Ruler170.Jets.conv_below
#print axioms Ruler170.Jets.v_cut
#print axioms Ruler170.Jets.v_lower
#print axioms Ruler170.Jets.v_edge
