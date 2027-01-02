module

public import Ruler170.Sampled

/-!
# Error budget and inverse bounds obtained from cell tests
-/

@[expose] public section
open Matrix MeasureTheory Set
noncomputable section

namespace Ruler170.Stationary.Mesh

variable {s d U a z : ℝ} {k : Side} {h g : ℝ → ℝ}

private theorem budget (hs : s ∈ axis) (hsd : |s-b₀| ≤ d)
    (hu : 0 ≤ U) (hz : 0 ≤ z) (hh : ∀ t, |h t| ≤ 1.6)
    (i : Idx) (e : Idx → ℝ) (he : ∑ j, e j ≤ U) :
    (∑ j, (dx s * (e j + 2*z) + |mat k h i j - dx s * sample k h i j|)) ≤
      0.0021 * (U + 400*(2*z)) + 3.2*d := by
  have p := width hs
  have w : |dx b₀ - dx s| ≤ d/400 := by
    unfold dx
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hsd).1],
      by linarith only [(abs_le.mp hsd).2]⟩
  have cost (j : Idx) : |mat k h i j - dx s * sample k h i j| ≤ d/400*3.2 := by
    change |dx b₀ * sample k h i j - dx s * sample k h i j| ≤ _
    rw [← sub_mul,abs_mul]
    exact mul_le_mul w (sample_bound hh _ _) (abs_nonneg _) ((abs_nonneg _).trans w)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib]
  apply add_le_add
  · have eq : ∑ _ : Idx, 2*z = 400*(2*z) := by simp [Idx]
    rw [eq]
    exact (mul_le_mul_of_nonneg_left (add_le_add_left he _) p.1.le).trans
      (mul_le_mul_of_nonneg_right p.2 (by positivity))
  · apply (Finset.sum_le_sum (fun j _ ↦ cost j)).trans_eq
    simp [Idx]
    ring

theorem nearby {u v : ℝ} (tests : Oscillation k h d U) (hu : 0 ≤ U)
    (hh : ∀ t, |h t| ≤ 1.6) (hs : s ∈ axis) (hsd : |s-b₀| ≤ d)
    (hg : Piece s g) (ha : |a-a₀| ≤ u) (err : ∀ t, |g t - h t| ≤ z)
    (pay : u + (0.0021*(U+400*(2*z)) + 3.2*d) ≤ v) :
    Nearby s (op k a g) ((grid hs).model a₀ (mat k h)) v := by
  obtain ⟨E,he,hE⟩ := tests
  intro f hf r hr hfr t ht
  let i := (grid hs).index t
  have hi : t ∈ (grid hs).part i := ((grid hs).member i t).mpr ⟨ht,rfl⟩
  have hz := (abs_nonneg _).trans (err 0)
  have hh' (j : Idx) (y : ℝ) (hy : y ∈ (grid hs).part j) :
      |kernel k g t y - sample k h i j| ≤ E i j + 2*z := by
    have e1 := hE i j t y (close hs hsd hi) (close hs hsd hy)
    have e2 := variation (k := k) z err t y
    rw [show kernel k g t y - sample k h i j = (kernel k h t y - sample k h i j) +
      (kernel k g t y - kernel k h t y) by ring]
    exact (abs_add_le _ _).trans (add_le_add e1 e2)
  have quad := (grid hs).quadrature hf (int_kernel k hg hf t) hr hfr (mat k h) i
    (sample k h i) (fun j ↦ E i j + 2*z) hh'
  have qa := quad.trans (mul_le_mul_of_nonneg_right
    (budget (k := k) hs hsd hu hz hh i (E i) (he i)) hr)
  have cost : |a*f t - a₀*f t| ≤ u*r := by
    rw [← sub_mul,abs_mul]
    exact mul_le_mul ha (hfr _) (abs_nonneg _) ((abs_nonneg _).trans ha)
  rw [formula k hg hf,(grid hs).at_point ht,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add cost qa).trans (by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right pay hr))

/-- The witness on the two 400 by 400 matrices and the cellwise
oscillations. These tests contain no function to be solved for. -/
structure Tests (h : ℝ → ℝ) : Prop where
  height : ∀ t, |h t| ≤ 1.6
  primal : Rows a₀ 2.769 6.02 (mat .primal h)
  dual : Rows a₀ 1.6385 4.22 (mat .dual h)
  centre : Oscillation .primal h 0 5.86
  all : ∀ k, Oscillation k h 0.0001 6.12

namespace Tests

variable (T : Tests h)
include T

theorem fine (p : Piece b₀ h) : Inverse a₀ b₀ h 6.514 := by
  have c := nearby (a := a₀) (g := h) (z := 0) (u := 0) (v := 0.01236)
    T.centre (by norm_num) T.height centre_mem (by simp) p
    (by simp) (by simp) (by norm_num)
  have H := ((grid centre_mem).resolvent T.primal).move (regular _ p)
    ((grid centre_mem).regular _) c (R := 6.514)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨H.onto,H.norm⟩

private theorem broad (k : Side) (hs : s ∈ axis) (hg : Piece s g)
    (ha : |a-a₀| ≤ 0.00036) (err : ∀ t, |g t - h t| ≤ 0.00381) :
    Nearby s (op k a g) ((grid hs).model a₀ (mat k h)) 0.0201 := by
  apply nearby (T.all k) (by norm_num) T.height hs _ hg ha err (by norm_num)
  obtain ⟨hl,hu⟩ := axis_bounds hs
  unfold b₀
  apply abs_le.mpr
  constructor <;> linarith only [hl,hu]

theorem direct (hs : s ∈ axis) (hg : Piece s g)
    (ha : |a-a₀| ≤ 0.00036) (err : ∀ t, |g t - h t| ≤ 0.00381) :
    Inverse a s g 7.726 := by
  have H := ((grid hs).resolvent T.primal).move (regular _ hg)
    ((grid hs).regular _) (T.broad .primal hs hg ha err) (R := 7.726)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨H.onto,H.norm⟩

theorem transpose (hs : s ∈ axis) (hg : Piece s g)
    (ha : |a-a₀| ≤ 0.00036) (err : ∀ t, |g t - h t| ≤ 0.00381) :
    AdjInverse a s g := by
  have H := ((grid hs).resolvent T.dual).move (regular _ hg)
    ((grid hs).regular _) (T.broad .dual hs hg ha err) (R := 4.984)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨H.onto,H.norm⟩

end Tests
end Ruler170.Stationary.Mesh
#print axioms Ruler170.Stationary.Mesh.Tests.fine
#print axioms Ruler170.Stationary.Mesh.Tests.direct
#print axioms Ruler170.Stationary.Mesh.Tests.transpose
