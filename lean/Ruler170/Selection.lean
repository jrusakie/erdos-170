module

public import Ruler170.Tables
public import Ruler170.Stationary

/-!
# From fixed tables to the unique stationary value
-/

@[expose] public section
open MeasureTheory Set
noncomputable section

namespace Ruler170.Stationary.Tables

variable {h v p : ℝ → ℝ} (T : Tables h v p) {s : ℝ}
include T

theorem slope_error (hs : s ∈ axis) (t : ℝ) (ht : t ∈ Icc s 1) :
    |linear a₀ h (padded s p (p b₀)) t + h t| ≤ 0.00254 := by
  let q := padded s p (p b₀)
  have ap := axis_left centre_mem T.slope.piece
  have aq := axis_left hs (Pad.piece T.slope.piece s (p b₀))
  have area := Pad.cost T.slope.piece hs (T.response b₀) (fun x _ ↦ T.response x)
  obtain ⟨d,e⟩ := Pad.mixed aq ap (axis_left centre_mem T.primal) T.mesh.height t
  have base : |a₀*q t + corr h p t + corr p h t + h t| ≤ 0.00084 := by
    unfold q
    rw [Pad.point ht]
    split
    · rename_i u
      rw [T.primal.off t (fun h ↦ not_lt.mpr h.1 u),add_zero]
      exact T.left_p t ⟨(axis_bounds hs).1.trans ht.1,u⟩
    · rename_i u
      exact (T.slope.residual _ ⟨le_of_not_gt u,ht.2⟩).trans (by norm_num)
  unfold linear
  apply abs_le.mpr
  constructor
  · linarith only [area,(abs_le.mp d).1,(abs_le.mp e).1,(abs_le.mp base).1]
  · linarith only [area,(abs_le.mp d).2,(abs_le.mp e).2,(abs_le.mp base).2]

theorem origin_lower (hs : s ∈ axis) : 5.28 ≤ padded s p (p b₀) s := by
  have up := (axis_bounds hs).2
  rw [Pad.point ⟨le_rfl,show s ≤ 1 by linarith⟩]
  split
  · linarith only [T.origin]
  · rename_i u
    exact T.direction _ ⟨le_of_not_gt u,up⟩

theorem direction_test (hs : s ∈ axis) : Direction a₀ s (padded s h 0) 7.726 5.24 5.32 := by
  let q := padded s p (p b₀)
  have piece := Pad.piece T.slope.piece s (p b₀)
  have height : ∀ t, |q t| ≤ 5.283 := Pad.height T.response (T.response _)
  refine ⟨q,0.00255,piece,by norm_num,?_,?_,?_⟩
  · intro t ht
    obtain ⟨d,e⟩ := Pad.mixed (axis_left hs (Pad.piece T.primal s 0))
      (axis_left centre_mem T.primal) (axis_left hs piece) height t
    have B := T.slope_error hs t ht
    rw [Pad.zero_on T.primal ht]
    unfold linear at B ⊢
    apply abs_le.mpr
    constructor
    · linarith only [(T.clipped hs).2,(abs_le.mp d).1,(abs_le.mp e).1,(abs_le.mp B).1]
    · linarith only [(T.clipped hs).2,(abs_le.mp d).2,(abs_le.mp e).2,(abs_le.mp B).2]
  · exact le_trans (by norm_num : (5.24:ℝ)+7.726*0.00255 ≤ 5.28) (T.origin_lower hs)
  · intro t
    linarith only [height t]

theorem trial (hs : s ∈ axis) : Trial a₀ s (padded s h 0) := by
  have piece := Pad.piece T.primal s 0
  obtain ⟨L,U⟩ := axis_bounds hs
  refine ⟨hs,by norm_num [a₀],?_,⟨piece,T.mesh.direct hs piece (by norm_num)
    (fun t ↦ ((T.clipped hs).1 t).trans (by norm_num)),T.direction_test hs,by norm_num⟩,
    ?_,T.primal_error hs⟩
  · intro t ht
    have H := abs_sub_le (padded s h 0 t) (h t) (model t)
    linarith only [H,(T.clipped hs).1 t,T.poly t ht]
  · rw [Pad.zero_on T.primal ⟨le_rfl,show s ≤ 1 by linarith⟩]
    rcases lt_or_ge s b₀ with u|u
    · rw [T.primal.off _ (fun h ↦ not_lt.mpr h.1 u),abs_zero]
      norm_num
    · exact T.near _ ⟨u,U⟩

theorem central : Central h := by
  have id : padded b₀ h 0 = h := by
    ext t
    by_cases ht : t ∈ Icc b₀ 1
    · exact Pad.zero_on T.primal ht
    · rw [(Pad.piece T.primal b₀ 0).off _ ht,T.primal.off _ ht]
  have C := T.trial centre_mem
  rw [id] at C
  refine ⟨C,⟨T.primal,T.mesh.fine T.primal,?_,by norm_num⟩,T.node,T.first,T.mass_test⟩
  refine ⟨p,2.63e-43,T.slope.piece,by norm_num,T.slope.residual,?_,?_⟩
  · linarith only [T.origin]
  · intro t
    linarith only [T.response t]

theorem family : Family h :=
  ⟨T.central,fun _ hs ↦ ⟨_,T.trial hs,(T.clipped hs).1⟩,T.mesh.height⟩

theorem multipliers : Multipliers h v := by
  refine ⟨T.family,T.dual,T.height,T.edge,?_,fun _ hs _ _ hf ↦ T.mesh.transpose hs hf⟩
  intro s hs
  refine ⟨_,Pad.piece T.dual s (v b₀),Pad.height T.height (T.height _),?_,
    fun _ hu ↦ Pad.late T.dual hs hu,T.adj_error hs⟩
  intro t ht
  rw [Pad.point ht]
  split
  · exact T.lower _ ⟨le_rfl,by norm_num [b₀]⟩
  · rename_i u
    exact T.lower _ ⟨le_of_not_gt u,ht.2⟩

theorem responses : Responses h p := by
  refine ⟨T.family,T.slope,?_,fun _ hs _ _ hf ha he ↦ (T.mesh.direct hs hf ha he).norm⟩
  intro s hs
  have piece := Pad.piece T.slope.piece s (p b₀)
  refine ⟨_,piece,Pad.height T.slope.height (T.slope.height _),?_,T.origin_lower hs,
    fun _ hu ↦ Pad.late T.slope.piece hs hu,fun _ ht ↦ (T.slope_error hs _ ht).trans (by norm_num)⟩
  have D := Pad.cost T.slope.piece hs (T.response b₀) (fun t _ ↦ T.response t)
  exact (Pad.area piece T.slope.piece).trans (by linarith only [D,T.slope.area])

theorem arc : Arc h v p := ⟨T.multipliers,T.responses,T.weight⟩

theorem select : Value number ∧ ∀ c, Value c → c = number := T.arc.number_spec

end Ruler170.Stationary.Tables
#print axioms Ruler170.Stationary.Tables.arc
#print axioms Ruler170.Stationary.Tables.select
