module

public import Ruler170.EnclosePoint

/-!
# Derivative bounds and strict budget at the double cut
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

noncomputable section

theorem M_pos : (0:ℝ) < M := by norm_num [M]
theorem D₁_pos : (0:ℝ) < ((M*width:ℤ):ℝ) := by
  rw [Int.cast_mul]
  exact mul_pos M_pos width_pos
theorem D₂_pos : (0:ℝ) < ((M*width*width:ℤ):ℝ) := by
  rw [Int.cast_mul]
  exact mul_pos D₁_pos width_pos

theorem g_double : 0.5344 ≤ poly (2*b₀) := by
  have H := loc₂
  have a : (Box.mk (-528560000000) (-528558000000)).Holds ((unit:ℝ)*loc (2*b₀)) := by
    norm_num [Box.Holds,unit]
    constructor <;> linarith only [H.1,H.2]
  have L := (from_box (sound M_pos a turn)).1
  norm_num [P₁,P₂,poly,value] at L ⊢
  exact L

theorem first_slope : 0 ≤ P₁ b₀ ∧ P₁ b₀ ≤ 3.07 := by
  have a : (Box.mk (-unit) (-unit)).Holds ((unit:ℝ)*loc b₀) := by
    simp [Box.Holds,loc₀]
  have L := from_box (sound D₁_pos a start)
  norm_num [P₁,P₂,poly,value] at L ⊢
  exact L

theorem before_turn (x : ℝ) (e : x ∈ Icc b₀ (2*b₀)) : 0 ≤ P₁ x := by
  have a : (Box.mk (-unit) (-528000000000)).Holds ((unit:ℝ)*loc x) := by
    refine ⟨(loc_scale ⟨e.1,e.2.trans b_hi.le⟩).1,?_⟩
    norm_num [unit]
    linarith only [(loc_mono e.2).trans loc₂.2]
  have L := (from_box (sound D₁_pos a early)).1
  norm_num [P₁,P₂,poly,value] at L ⊢
  exact L

theorem second (x : ℝ) (e : x ∈ Icc b₀ top) : -9.2 ≤ P₂ x ∧ P₂ x ≤ 5.5 := by
  have L := from_box (sound D₂_pos (loc_scale e) curvature)
  norm_num [P₁,P₂,poly,value] at L ⊢
  exact L

theorem downward (x : ℝ) (e : x ∈ Icc (2*b₀) top) : P₂ x ≤ 0 := by
  have a : (Box.mk (-530000000000) unit).Holds ((unit:ℝ)*loc x) := by
    refine ⟨?_,(loc_scale ⟨b_pair.le.trans e.1,e.2⟩).2⟩
    norm_num [unit]
    linarith only [loc₂.1.trans (loc_mono e.1)]
  have L := (from_box (sound D₂_pos a late)).2
  norm_num [P₁,P₂,poly,value] at L ⊢
  exact L

end

end Ruler170.Enclose
#print axioms Ruler170.Enclose.downward
