module

public import Ruler170.RapidClose

/-! Efecto del corte a la derecha. El multiplicador salta en b, y en
esa franja sólo se lo compara en L¹. -/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Rapid.Control
open Stationary Enclose

open Stationary.Solution

namespace Matches
variable {a b δ : ℝ} {h w : ℝ → ℝ} {p : Offer}
variable (S : Solution a b h w) (m : Matches p a b h w δ)
include S m

theorem base_size : size (p.G-h) ≤ 8*δ := by
  have H := ((m.G_piece S).sub S.1.piece).size_le S.1.start
    (by linarith only [m.nonneg] : 0 ≤ 9*δ) (m.all_base S)
  linarith only [H,m.nonneg]

theorem dual_size : size (p.Q-w) ≤ 3*δ := by
  have E (t : ℝ) : |(p.Q-w) t| ≤ (strip b p.grid.front 1.3 + strip b 1 δ) t := by
    simp only [Pi.sub_apply,Pi.add_apply]
    by_cases g : t ∈ Icc (p.grid.front:ℝ) 1
    · have h : t ∈ Icc b 1 := ⟨m.le.trans g.1,g.2⟩
      have a : strip b 1 δ t = δ := indicator_of_mem h _
      rw [a]
      exact (m.right t g).trans (le_add_of_nonneg_left (strip_pos (by norm_num) t))
    rw [Offer.Q,Grid.inside,indicator_of_notMem g,zero_sub,abs_neg]
    by_cases z : t ∈ Icc b 1
    · have l : t < p.grid.front := lt_of_not_ge fun r ↦ g ⟨r,z.2⟩
      have at_top : strip b p.grid.front 1.3 t = 1.3 :=
        indicator_of_mem (show t ∈ Icc b (p.grid.front:ℝ) from ⟨z.1,l.le⟩) _
      rw [at_top]
      exact ((w_inner S t).trans (by norm_num : (1.299999:ℝ) ≤ 1.3)).trans
        (le_add_of_nonneg_right (strip_pos m.nonneg t))
    rw [S.2.1.off _ z,abs_zero]
    exact add_nonneg (strip_pos (by norm_num) _) (strip_pos m.nonneg _)
  have k := strip_int b p.grid.front 1.3
  have j := strip_int b 1 δ
  have U := integral_mono ((m.Q_piece S).sub S.2.1.piece).integrable.abs (k.add j) E
  simp only [Pi.add_apply] at U
  rw [integral_add k j,strip_eval m.le,strip_eval (axis_one S.1.start)] at U
  unfold size
  linarith only [U,m.gap,m.nonneg,mul_nonneg S.1.start_pos.le m.nonneg]

theorem moment : |defect p.G p.Q| ≤ 16*δ := by
  have A := pair_right (w:=p.Q) ((m.G_piece S).sub S.1.piece).integrable (m.dual_cap S)
  rw [pair_sub ((m.Q_piece S).pair_int (m.G_piece S).integrable)
    ((m.Q_piece S).pair_int S.1.integrable)] at A
  have H (x : ℝ) : |h x| ≤ 1.6 := by
    rw [abs_of_nonneg (S.1.nonneg x)]
    exact S.h_top x
  have B := pair_left ((m.Q_piece S).sub S.2.1.piece).integrable H
  rw [pair_swap, pair_sub (S.1.piece.pair_int (m.Q_piece S).integrable)
    (S.1.piece.pair_int S.2.1.piece.integrable),pair_swap h p.Q,pair_swap h w] at B
  have C : 1 - pair w h = 0 := S.2.2
  change |1 - pair p.Q p.G| ≤ _
  rw [abs_le]
  constructor <;> linarith only [C,abs_le.mp A,abs_le.mp B,m.base_size S,m.dual_size S,m.nonneg]

theorem primary {x : ℝ} (hx : x ∈ Icc (p.grid.front:ℝ) 1) :
    |(p.u:ℝ)*p.G x + phi p.G x - 1| ≤ 30*δ := by
  have H (x : ℝ) : |h x| ≤ 1.6 := by
    rw [abs_of_nonneg (S.1.nonneg x)]
    exact S.h_top x
  have Y := (Pad.mixed (m.G_piece S) S.1.piece (m.G_piece S) (m.base_cap S) x).1
  have Z := (Pad.mixed (m.G_piece S) S.1.piece S.1.piece H x).2
  have U : |((p.u:ℝ)-a)*p.G x| ≤ δ*1.65 := by
    rw [abs_mul]
    exact mul_le_mul m.atom (m.base_cap S x) (abs_nonneg _) m.nonneg
  have V : |a*(p.G x-h x)| ≤ 1*δ := by
    rw [abs_mul,abs_of_pos S.1.atom_pos]
    exact mul_le_mul (by linarith only [(abs_le.mp S.1.atom).2]) (m.left x hx)
      (abs_nonneg _) (by norm_num)
  have E : a*h x + Stationary.corr h h x = 1 := S.1.eqn _ ⟨m.le.trans hx.1,hx.2⟩
  change |(p.u:ℝ)*p.G x + Stationary.corr p.G p.G x - 1| ≤ _
  rw [abs_le]
  constructor <;> linarith only [E,abs_le.mp U,abs_le.mp V,abs_le.mp Y,abs_le.mp Z,m.base_size S,m.nonneg]

theorem transpose {x : ℝ} (hx : x ∈ Icc (p.grid.front:ℝ) 1) :
    |adj p.u p.G p.Q x - 1| ≤ 35*δ := by
  have H (x : ℝ) : |h x| ≤ 1.6 := by
    rw [abs_of_nonneg (S.1.nonneg x)]
    exact S.h_top x
  have X := adj_change (m.G_piece S) S.1.piece (m.Q_piece S) m.atom (m.all_base S)
    (m.dual_cap S) x
  have Y := Pad.dual_difference S.1.piece S.2.1.piece (m.Q_piece S) H x
  have Z : |a*(p.Q x-w x)| ≤ 1*δ := by
    rw [abs_mul,abs_of_pos S.1.atom_pos]
    exact mul_le_mul (by linarith only [(abs_le.mp S.1.atom).2]) (m.right x hx)
      (abs_nonneg _) (by norm_num)
  have M := (m.Q_piece S).size_le S.1.start (by norm_num) (m.dual_cap S)
  have F := mul_le_mul_of_nonneg_right M (show 0 ≤ 9*δ+9*δ by linarith only [m.nonneg])
  have E : adj a h w x = 1 := S.2.1.eqn _ ⟨m.le.trans hx.1,hx.2⟩
  unfold adj at X E ⊢
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp X,abs_le.mp Y,abs_le.mp Z,E,F,m.dual_size S,m.nonneg]

end Matches
end Ruler170.Rapid.Control
#print axioms Ruler170.Rapid.Control.Matches.moment
#print axioms Ruler170.Rapid.Control.Matches.primary
#print axioms Ruler170.Rapid.Control.Matches.transpose
