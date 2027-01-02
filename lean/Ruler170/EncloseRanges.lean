module

public import Ruler170.EncloseClosed

/-!
# The verified ranges in the normalization of the stationary equations
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

theorem million_eq : (million:ℝ) = 1000000 := by norm_num [million]

theorem from_box {l r : ℤ} {x : ℝ} (h : (Box.mk l r).Holds (million*x)) :
    l/1000000 ≤ x ∧ x ≤ r/1000000 := by
  rw [million_eq] at h
  obtain ⟨a,b⟩ := h
  exact ⟨(div_le_iff₀ (by norm_num)).mpr (by rwa [mul_comm]),
    (le_div_iff₀ (by norm_num)).mpr (by rwa [mul_comm])⟩

theorem general {f : Data} {l r : ℤ} {n : ℕ} (a : f.valid = true)
    (b : f.check knot B ⟨l,r⟩ n = true) (x : ℝ) (e : x ∈ Icc b₀ 1) :
    l/1000000 ≤ f.val x ∧ f.val x ≤ r/1000000 := by
  exact from_box (Data.cert a b x e (by rwa [knot_eq,edge_end]))

theorem h_range (x : ℝ) : |seed.val x| ≤ 1.6 := by
  rw [← seed_eq]
  by_cases e : x ∈ Icc b₀ 1
  · have H := general forward_ok hbox x e
    norm_num at H
    exact abs_le.mpr ⟨by linarith only [H.1],by linarith only [H.2]⟩
  rw [Data.off forward_ok x e,abs_zero]
  norm_num

theorem v_range (x : ℝ) (e : x ∈ Icc b₀ 1) : 0.16 ≤ dual.val x ∧ dual.val x ≤ 1.3 := by
  have H := general dual_ok vbox x e
  norm_num at H
  exact ⟨by linarith only [H.1],by linarith only [H.2]⟩

theorem v_height (x : ℝ) : |dual.val x| ≤ 1.3 := by
  by_cases e : x ∈ Icc b₀ 1
  · have H := v_range x e
    exact abs_le.mpr ⟨by linarith only [H.1],H.2⟩
  rw [Data.off dual_ok x e,abs_zero]
  norm_num

theorem p_range (x : ℝ) : |slope.val x| ≤ 5.283 := by
  by_cases e : x ∈ Icc b₀ 1
  · have H := general slope_ok pbox x e
    norm_num at H
    exact abs_le.mpr ⟨by linarith only [H.1],by linarith only [H.2]⟩
  rw [Data.off slope_ok x e,abs_zero]
  norm_num

theorem h_piece : Piece b₀ seed.val := by
  refine ⟨?_,⟨1.6,h_range⟩,?_⟩
  · rw [← seed_eq]
    exact Data.meas _
  rw [← seed_eq]
  exact Data.off forward_ok

theorem v_piece : Piece b₀ dual.val :=
  ⟨Data.meas _,⟨1.3,v_height⟩,Data.off dual_ok⟩

theorem p_piece : Piece b₀ slope.val :=
  ⟨Data.meas _,⟨5.283,p_range⟩,Data.off slope_ok⟩

end Ruler170.Enclose
#print axioms Ruler170.Enclose.p_piece
