module

public import Ruler170.EncloseClamp

/-!
# Uniform comparison up to and including the last point
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

theorem central_bound (x : ℝ) (e : x ∈ Icc b₀ top) :
    |seed.val x - poly x| ≤ 0.000001 := by
  have E := Data.ok forward_ok
  simp only [forward] at E
  have a : x ∈ Icc b₀ 1 := ⟨e.1,e.2.trans (by norm_num [top,b₀])⟩
  obtain ⟨u,i,t,g⟩ := Chain.present E a
  have K := (Chain.inside E i).2.1
  have P : 0 < (((D:ℤ)*weight:ℤ):ℝ) :=
    by exact_mod_cast (show 0 < (D:ℤ)*weight by decide +kernel)
  have L : x ∈ Icc (edge knot) (edge (B-knot)) := by rwa [knot_eq,top_eq]
  have H := from_box (inspect_ok K t L P (List.all_eq_true.mp matches_all u i))
  rw [on_panel u K] at H
  rw [seed,g]
  norm_num at H
  exact abs_le.mpr ⟨by linarith only [H.1],by linarith only [H.2]⟩

theorem uniform (x : ℝ) (e : x ≤ 1) : |seed.val x - g x| ≤ 0.000001 := by
  rcases lt_or_ge x b₀ with a|a
  · rw [h_piece.off x (fun y ↦ a.not_ge y.1),ga a.le,sub_zero,abs_zero]
    norm_num
  rcases le_total x top with c|c
  · rw [gb ⟨a,c⟩]
    exact central_bound x ⟨a,c⟩
  have r : x ∈ Icc (edge (B-knot)) (edge B) := by
    rw [top_eq,edge_end]
    exact ⟨c,e⟩
  have H := from_box (Data.cert forward_ok last_box x ⟨a,e⟩ r)
  rw [gc c,← seed_eq]
  norm_num at H
  exact abs_le.mpr ⟨by linarith only [H.1],by linarith only [H.2]⟩

theorem global (x : ℝ) : -0.000001 ≤ seed.val x ∧ seed.val x ≤ 1.596001 := by
  rcases le_or_gt x 1 with h|h
  · have a := abs_le.mp (uniform x h)
    have c := g_range x
    exact ⟨by linarith only [a.1,c.1],by linarith only [a.2,c.2]⟩
  rw [h_piece.off x (fun y ↦ h.not_ge y.2)]
  norm_num

end Ruler170.Enclose
#print axioms Ruler170.Enclose.uniform
