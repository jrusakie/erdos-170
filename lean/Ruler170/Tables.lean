module

public import Ruler170.Padding
public import Ruler170.Curvature

/-!
# Tests on three fixed trial functions

All arguments in these inequalities range over fixed intervals. The data
do not involve a solution, a moving support, an operator inverse or an
estimate on an unknown function. They are the interface with the rational
checks in Appendix M.
-/

@[expose] public section
open MeasureTheory Set
noncomputable section

namespace Ruler170.Stationary

structure Tables (h v p : ℝ → ℝ) : Prop where
  mesh : Mesh.Tests h
  primal : Piece b₀ h
  dual : Piece b₀ v
  slope : Tangent h p
  node : |h b₀| ≤ 3.115e-44
  near : ∀ t ∈ Icc b₀ 0.160297, |h t| ≤ 0.000307
  poly : ∀ t ∈ Icc (0:ℝ) 1, |h t - model t| ≤ 0.00044
  mass_test : |mass a₀ h - centre| ≤ 2e-45
  first : ∀ t ∈ Icc b₀ 1, |a₀*h t + phi h t - 1| ≤ 2.225e-44
  transpose : ∀ t ∈ Icc b₀ 1, |adj a₀ h v t - 1| ≤ 1e-32
  lower : ∀ t ∈ Icc b₀ 1, 0.16 ≤ v t
  height : ∀ t, |v t| ≤ 1.3
  edge : ∀ t ∈ axis, corr v h t ≤ 0.899
  response : ∀ t, |p t| ≤ 5.283
  origin : 5.2829 ≤ p b₀
  direction : ∀ t ∈ Icc b₀ 0.160297, 5.28 ≤ p t
  left_h : ∀ t ∈ Ico 0.160103 b₀, |phi h t - 1| ≤ 0.000181
  left_v : ∀ t ∈ Ico 0.160103 b₀, |a₀*v b₀ + symm v h t - 1| ≤ 0.00012
  left_p : ∀ t ∈ Ico 0.160103 b₀, |a₀*p b₀ + corr h p t + corr p h t| ≤ 0.00084
  weight : 2.301 ≤ -form v p

namespace Pad

variable {s : ℝ} {f g v w : ℝ → ℝ}

theorem mixed (hf : Piece s f) (hg : Piece s g) (hv : Piece s v) {C : ℝ}
    (b : ∀ t, |v t| ≤ C) (t : ℝ) :
    |corr f v t - corr g v t| ≤ size (f-g)*C ∧
    |corr v f t - corr v g t| ≤ size (f-g)*C := by
  rw [← hf.corr_sub_left hg hv,← hv.corr_sub_right hf hg]
  exact ⟨hv.corr_size b (hf.sub hg).integrable _,hv.corr_left (hf.sub hg) b _⟩

theorem dual_difference (hf : Piece s f) (hv : Piece s v) (hw : Piece s w)
    (b : ∀ t, |f t| ≤ 1.6) (t : ℝ) :
    |symm w f t - symm v f t| ≤ size (w-v)*3.2 := by
  have E : symm w f t - symm v f t = pair (w-v) (fun u ↦ f (t-u)+f (t+u)) := by
    unfold symm pair
    rw [← integral_sub (hw.kernel_int hf t) (hv.kernel_int hf t)]
    simp only [Pi.sub_apply,sub_mul]
  rw [E]
  exact pair_left (hw.sub hv).integrable fun u ↦
    (abs_add_le _ _).trans ((add_le_add (b _) (b _)).trans_eq (by norm_num))

end Pad

namespace Tables

variable {h v p : ℝ → ℝ} (T : Tables h v p) {s : ℝ}
include T

theorem clipped (hs : s ∈ axis) :
    (∀ x, |padded s h 0 x - h x| ≤ 0.000307) ∧ size (padded s h 0 - h) ≤ 3.07e-8 :=
  ⟨Pad.diff T.primal hs (by norm_num) T.near,
    (Pad.cost T.primal hs (by norm_num) T.near).trans (by norm_num)⟩

theorem primal_error (hs : s ∈ axis) (t : ℝ) (ht : t ∈ Icc s 1) :
    |a₀*padded s h 0 t + phi (padded s h 0) t - 1| ≤ 0.000192 := by
  let g := padded s h 0
  have hp := axis_left centre_mem T.primal
  have hg := axis_left hs (Pad.piece T.primal s 0)
  have size_g := (T.clipped hs).2
  have bh : ∀ x, |g x| ≤ 1.6 := Pad.height T.mesh.height (by norm_num)
  have cross := (Pad.mixed hg hp hg bh t).1
  have other := (Pad.mixed hg hp hp T.mesh.height t).2
  have base : |a₀*h t + phi h t - 1| ≤ 0.000181 := by
    rcases lt_or_ge t b₀ with u|u
    · have h0 := T.primal.off t (fun h ↦ not_lt.mpr h.1 u)
      rw [h0,mul_zero,zero_add]
      exact T.left_h t ⟨(axis_bounds hs).1.trans ht.1,u⟩
    · exact (T.first _ ⟨u,ht.2⟩).trans (by norm_num)
  rw [Pad.zero_on T.primal ht]
  change |a₀*h t + corr g g t - 1| ≤ _
  change |a₀*h t + corr h h t - 1| ≤ _ at base
  apply abs_le.mpr
  constructor
  · linarith only [size_g,(abs_le.mp cross).1,(abs_le.mp other).1,(abs_le.mp base).1]
  · linarith only [size_g,(abs_le.mp cross).2,(abs_le.mp other).2,(abs_le.mp base).2]

theorem adj_error (hs : s ∈ axis) (t : ℝ) (ht : t ∈ Icc s 1) :
    |adj a₀ h (padded s v (v b₀)) t - 1| ≤ 0.00084 := by
  let w := padded s v (v b₀)
  have area := Pad.cost T.dual hs (T.height b₀) (fun t _ ↦ T.height t)
  have diff := Pad.dual_difference (axis_left centre_mem T.primal)
    (axis_left centre_mem T.dual) (axis_left hs (Pad.piece T.dual s (v b₀))) T.mesh.height t
  have base : |a₀*w t + symm v h t - 1| ≤ 0.00012 := by
    unfold w
    rw [Pad.point ht]
    split
    · rename_i u
      exact T.left_v t ⟨(axis_bounds hs).1.trans ht.1,u⟩
    · rename_i u
      exact (T.transpose _ ⟨le_of_not_gt u,ht.2⟩).trans (by norm_num)
  unfold adj
  apply abs_le.mpr
  constructor
  · linarith only [area,(abs_le.mp diff).1,(abs_le.mp base).1]
  · linarith only [area,(abs_le.mp diff).2,(abs_le.mp base).2]

end Tables
end Ruler170.Stationary
#print axioms Ruler170.Stationary.Tables.primal_error
#print axioms Ruler170.Stationary.Tables.adj_error
