module

public import Ruler170.RapidTrunc

/-! Una aproximación de los dos perfiles en su soporte común basta para
la aceptación del lector. No se suponen ecuaciones para los ensayos. -/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Rapid.Control
open Stationary Enclose

open Exact.Short

variable {a b δ : ℝ} {h w : ℝ → ℝ} {p : Offer}

theorem seed_hi (t : ℝ) (e : t ∈ Icc (0.8398:ℝ) 1) :
    |seed.val t - 1.5959| ≤ 0.00044 := by
  have K : t ∈ Icc b₀ 1 := ⟨le_trans (by norm_num [b₀]) e.1,e.2⟩
  have G : t ∈ Icc (edge right) (edge B) := by rwa [right_eq,edge_end]
  have H := from_box (Data.cert forward_ok plateau t K G)
  rw [← seed_eq]
  norm_num at H
  exact abs_le.mpr ⟨by linarith only [H.1],by linarith only [H.2]⟩

namespace Matches
variable (S : Solution a b h w) (m : Matches p a b h w δ)
include S m

theorem near_seed {x : ℝ} (hx : x ∈ Icc (p.grid.front:ℝ) 1) :
    |p.G x - seed.val x| ≤ 0.000002 :=
  (abs_sub_le _ (h x) _).trans ((add_le_add (m.left x hx) (S.primal_close x)).trans
    (by linarith only [m.width]))

theorem ready {e : ℚ} (he : 0 < e) (hδ : 200*δ ≤ (e:ℝ)) : Margin p e := by
  refine ⟨he,m.front S,?_,?_,(m.at_edge S).trans ?_,(m.moment S).trans ?_,
    fun x _ ↦ m.base_cap S x,fun x _ ↦ m.dual_cap S x,?_,?_,?_,
    fun _ hx ↦ (m.primary S hx).trans ?_,fun _ hx ↦ (m.transpose S hx).trans ?_⟩
  · apply (Rat.cast_le (K:=ℝ)).mp
    rw [Rat.cast_ofScientific]
    exact m.start S
  · have R := verified_residuals.narrow.toTables.narrow S
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [Rat.cast_abs,Rat.cast_sub,Rat.cast_ofScientific,Rat.cast_ofScientific]
    rw [abs_le]
    constructor <;> linarith only [R.1,R.2.1,abs_le.mp m.atom,m.width]
  · linarith only [hδ,m.nonneg]
  · linarith only [hδ,m.nonneg]
  · intro x hx
    have H := m.near_seed S ⟨hx.1,hx.2.trans (by norm_num)⟩
    have V : |seed.val x| ≤ 0.000307 := by
      rcases le_or_gt b₀ x with k|k
      · exact h_near x ⟨k,hx.2.trans (by norm_num)⟩
      rw [h_piece.off _ (fun j ↦ k.not_ge j.1),abs_zero]
      norm_num
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp H,abs_le.mp V]
  · intro x hx
    have H := m.near_seed S ⟨(m.start S).trans hx.1,hx.2.trans (by norm_num)⟩
    exact (abs_sub_le _ (seed.val x) _).trans ((add_le_add H (center_bound x hx)).trans (by norm_num))
  · intro x hx
    have H := m.near_seed S ⟨(m.start S).trans ((by norm_num : (0.1602:ℝ) ≤ 0.8398).trans hx.1),hx.2⟩
    exact (abs_sub_le _ (seed.val x) _).trans ((add_le_add H (seed_hi x hx)).trans (by norm_num))
  · linarith only [hδ,m.nonneg]
  · linarith only [hδ,m.nonneg]

theorem accepts {d n : ℕ} (L : Layout p d) (hδ : 200*δ ≤ (tolerance n:ℝ)) :
    verify n p = some (Offer.dyadic n p.massQ) ∧
    |(Offer.dyadic n p.massQ : ℝ)-answer| < (1/2:ℝ)^n :=
  guaranteed L (m.ready S (by unfold tolerance; positivity) hδ)

end Matches

end Ruler170.Rapid.Control
#check @Ruler170.Rapid.Control.Matches.accepts
#print axioms Ruler170.Rapid.Control.Matches.accepts
