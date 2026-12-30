module

public import Ruler170.EncloseComparison

/-!
# Verified comparison to the full window, with the specified endpoint convention
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

theorem left_eq : edge left = 0.1602 := by norm_num [edge,left,B]
theorem right_eq : edge right = 0.8398 := by norm_num [edge,right,B]

theorem center_bound (x : ℝ) (e : x ∈ Icc (0.1602:ℝ) 0.8398) :
    |seed.val x - quintic (3*x-3/2)| ≤ 0.00044 := by
  have E := Data.ok forward_ok
  simp only [forward] at E
  have a : x ∈ Icc b₀ 1 := ⟨le_trans (by norm_num [b₀]) e.1,e.2.trans (by norm_num)⟩
  obtain ⟨u,i,t,g⟩ := Chain.present E a
  have K := (Chain.inside E i).2.1
  have P : 0 < (((D:ℤ)*factor:ℤ):ℝ) :=
    by exact_mod_cast (show 0 < (D:ℤ)*factor by decide +kernel)
  have L : x ∈ Icc (edge left) (edge right) := by rwa [left_eq,right_eq]
  have H := from_box (inspect_ok K t L P (List.all_eq_true.mp center u i))
  rw [coefficients u K] at H
  rw [seed,g]
  norm_num at H
  exact abs_le.mpr ⟨by linarith only [H.1],by linarith only [H.2]⟩

theorem h_window (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |seed.val x - model x| ≤ 0.00044 := by
  rw [model]
  split
  · next e =>
    rw [sub_zero]
    rcases lt_or_ge x b₀ with a|a
    · rw [h_piece.off x (fun y ↦ a.not_ge y.1),abs_zero]
      norm_num
    exact (h_near x ⟨a,e.trans_le (by norm_num) |>.le⟩).trans (by norm_num)
  · next e =>
    split
    · next a =>
      have t : x ∈ Icc b₀ 1 := ⟨(show b₀ < 0.8398 by norm_num [b₀]).trans a |>.le, hx.2⟩
      have g : x ∈ Icc (edge right) (edge B) := by
        rw [right_eq,edge_end]
        exact ⟨a.le,t.2⟩
      have H := from_box (Data.cert forward_ok plateau x t g)
      rw [← seed_eq]
      norm_num at H
      exact abs_le.mpr ⟨by linarith only [H.1],by linarith only [H.2]⟩
    · next a => exact center_bound x ⟨le_of_not_gt e,le_of_not_gt a⟩

end Ruler170.Enclose
#print axioms Ruler170.Enclose.h_window
