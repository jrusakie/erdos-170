module

public import Ruler170.RapidGate
public import Ruler170.TraceAdjointAccuracy

/-! Margen de entrada en la ventana. El corte racional se toma por
la derecha del verdadero. Las estimaciones no requieren que los nudos
de ambos perfiles estén alineados. -/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Rapid.Control
open Stationary Enclose

theorem v_inner : Enclose.dual.check knot Exact.Short.B ⟨160000,1299990⟩ 4 = true := by
  decide +kernel

variable {a b δ : ℝ} {h w : ℝ → ℝ} {p : Offer}

theorem w_inner (S : Solution a b h w) (t : ℝ) : |w t| ≤ 1.299999 := by
  by_cases e : t ∈ Icc b 1
  · have H := general dual_ok v_inner _ (S.freeze_info e).1
    norm_num at H
    exact abs_le.mpr ⟨by linarith only [H.1,(abs_le.mp (S.w_close _ e)).1],
      by linarith only [H.2,(abs_le.mp (S.w_close _ e)).2]⟩
  rw [S.2.1.off _ e,abs_zero]
  norm_num

structure Matches (p : Offer) (a b : ℝ) (h w : ℝ → ℝ) (δ : ℝ) : Prop where
  le : b ≤ p.grid.front
  gap : (p.grid.front:ℝ) - b ≤ δ
  width : δ ≤ 0.000001
  atom : |(p.u:ℝ) - a| ≤ δ
  left : ∀ x ∈ Icc (p.grid.front:ℝ) 1, |p.G x - h x| ≤ δ
  right : ∀ x ∈ Icc (p.grid.front:ℝ) 1, |p.Q x - w x| ≤ δ

namespace Matches
variable (S : Solution a b h w) (m : Matches p a b h w δ)
include m

theorem nonneg : 0 ≤ δ := (abs_nonneg _).trans m.atom

include S

theorem start : (p.grid.front:ℝ) ≤ 0.1602 := by
  linarith only [m.gap,m.width,(verified_residuals.narrow.toTables.narrow S).2.2.2]

theorem front : (p.grid.front:ℝ) ∈ axis :=
  ⟨(axis_bounds S.1.start).1.trans m.le,(m.start S).trans (by norm_num)⟩

theorem at_edge : |p.G p.grid.front| ≤ 10*δ := by
  have H := S.h_step le_rfl m.le (axis_one (m.front S))
  rw [S.1.boundary,sub_zero] at H
  have W := m.left _ ⟨le_rfl,axis_one (m.front S)⟩
  exact abs_le.mpr ⟨by linarith only [abs_le.mp H,abs_le.mp W,m.gap,m.nonneg],
    by linarith only [abs_le.mp H,abs_le.mp W,m.gap,m.nonneg]⟩

theorem all_base (x : ℝ) : |p.G x - h x| ≤ 9*δ := by
  by_cases g : x ∈ Icc (p.grid.front:ℝ) 1
  · exact (m.left x g).trans (by linarith only [m.nonneg])
  rw [Offer.G,Grid.inside,indicator_of_notMem g,zero_sub,abs_neg]
  by_cases y : x ∈ Icc b 1
  · have P := S.h_step le_rfl y.1 y.2
    rw [S.1.boundary,sub_zero] at P
    have X : x < p.grid.front := lt_of_not_ge fun e ↦ g ⟨e,y.2⟩
    linarith only [P,X,m.gap,m.nonneg]
  rw [S.1.off _ y,abs_zero]
  linarith only [m.nonneg]

theorem base_cap (x : ℝ) : |p.G x| ≤ 1.65 := by
  have H := m.all_base S x
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp H).1,S.1.nonneg x,m.width],
    by linarith only [(abs_le.mp H).2,S.h_top x,m.width]⟩

theorem dual_cap (x : ℝ) : |p.Q x| ≤ 1.3 := by
  by_cases e : x ∈ Icc (p.grid.front:ℝ) 1
  · exact abs_le.mpr ⟨by linarith only [abs_le.mp (m.right x e),abs_le.mp (w_inner S x),m.width],
      by linarith only [abs_le.mp (m.right x e),abs_le.mp (w_inner S x),m.width]⟩
  rw [Offer.Q,Grid.inside,indicator_of_notMem e,abs_zero]
  norm_num

theorem G_piece : Piece b p.G := by
  apply Piece.extend (s:=(p.grid.front:ℝ)) _ m.le
  apply p.grid.vector p.g 1.65 _ (by norm_num)
  intro x hx
  have Q := m.base_cap S x
  rw [Offer.G,p.grid.on_grid p.g hx] at Q
  rw [Rat.cast_ofScientific]
  exact Q

theorem Q_piece : Piece b p.Q := by
  apply Piece.extend (s:=(p.grid.front:ℝ)) _ m.le
  apply p.grid.vector p.q 1.3 _ (by norm_num)
  intro x hx
  have Q := m.dual_cap S x
  rw [Offer.Q,p.grid.on_grid p.q hx] at Q
  rw [Rat.cast_ofScientific]
  exact Q

end Matches
end Ruler170.Rapid.Control
#print axioms Ruler170.Rapid.Control.w_inner
#print axioms Ruler170.Rapid.Control.Matches.Q_piece
