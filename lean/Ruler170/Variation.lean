module

public import Ruler170.Selection

/-!
# The first variation at the solution

This is characterized by the linear equation. Its normalization follows
from the transpose equation and stationarity, with no derivative of a
moving support presumed.
-/

@[expose] public section
open MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary

structure Variation (a s : ℝ) (f g : ℝ → ℝ) : Prop where
  piece : Piece s g
  eqn : ∀ t ∈ Icc s 1, linear a f g t = - f t

variable {a s : ℝ} {f w h v p g : ℝ → ℝ}

theorem Variation.total (S : Solution a s f w) (V : Variation a s f g) :
    (∫ x, g x) = -1 := by
  have E := S.2.1.test S.1.piece V.piece
  have D := S.2.2
  rw [← E,pair]
  have F : (fun t ↦ w t * linear a f g t) = fun t ↦ -(w t * f t) := by
    funext t
    by_cases ht : t ∈ Icc s 1
    · rw [V.eqn t ht,mul_neg]
    · rw [S.2.1.off t ht,zero_mul,zero_mul,neg_zero]
  rw [F,integral_neg]
  unfold defect at D
  linarith only [D]

namespace Tables
variable (T : Tables h v p)
include T

theorem inverse_at (A : Candidate a s f) : Inverse a s f 7.726 :=
  T.mesh.direct A.start A.piece (T.family.full A).1 (T.family.full A).2

theorem variation (A : Candidate a s f) : ∃! g, Variation a s f g := by
  have I := T.inverse_at A
  obtain ⟨q,hq,E⟩ := I.onto (fun t ↦ -f t) A.measurable.neg
    ⟨1.75,fun t _ ↦ by rw [abs_neg]; exact A.height t⟩
  refine ⟨q,⟨hq,E⟩,?_⟩
  intro r R
  have h := I.norm (r-q) (R.piece.sub hq) 0 le_rfl (fun t ht ↦ by
    rw [linear_sub A.piece R.piece hq,R.eqn t ht,E t ht,sub_self,abs_zero])
  funext t
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa only [Pi.sub_apply,mul_zero] using h t))

theorem variation_size (A : Candidate a s f) (V : Variation a s f g) :
    size g ≤ 2.62 := by
  obtain ⟨ha,hf⟩ := T.family.full A
  obtain ⟨r,R,M,Q,_,_,U⟩ := T.responses.patch _ A.start
  have c := linear_change (axis_left A.start A.piece) (axis_left centre_mem T.primal)
    (axis_left A.start R) ha hf M Q
  have e := (T.inverse_at A).norm (g-r) (V.piece.sub R) 0.0286 (by norm_num)
    (fun t ht ↦ by
      rw [linear_sub A.piece V.piece R,V.eqn t ht,abs_le]
      constructor <;> linarith only [abs_le.mp (c t),abs_le.mp (U t ht),abs_le.mp (hf t)])
  have hsize := (V.piece.sub R).size_le A.start (by norm_num) e
  exact (Pad.area V.piece R).trans (by linarith only [Q,hsize])

theorem narrow (S : Solution a s f w) :
    0.62660077360 ≤ a ∧ a ≤ 0.62660077362 ∧ 0.16 ≤ s ∧ s ≤ 0.1601971606 := by
  obtain ⟨l,u,d,e,_⟩ := T.arc.locate S
  unfold a₀ at l u
  unfold b₀ at d e
  constructor
  · linarith only [l]
  exact ⟨by linarith only [u],by linarith only [e],by linarith only [d]⟩

end Tables
end Ruler170.Stationary
#print axioms Ruler170.Stationary.Tables.variation
#print axioms Ruler170.Stationary.Variation.total
#print axioms Ruler170.Stationary.Tables.variation_size
