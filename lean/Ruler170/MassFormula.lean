module

public import Ruler170.TwoStrips

/-!
# Exact variation of the mass and a two-sided supporting inequality

The derivative is identified without differentiating a parametrized
solution. The bounds on the remainder also control the change of defect.
-/

@[expose] public section
open MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary
variable {a b s r : ℝ} {w h p v f g : ℝ → ℝ}

theorem first_slack (A : Candidate a s f) (B : Candidate b r g) (d : Adjoint a s f w) :
    (∫ t, slackP a f g w t) = (∫ t, (g-f) t) - pair w (linear a f (g-f)) := by
  have hd := (axis_left B.start B.piece).sub (axis_left A.start A.piece)
  rw [d.piece.transpose A.piece hd]
  have E (t : ℝ) : slackP a f g w t = (g-f) t - (g-f) t * adj a f w t := by
    rw [slackP,Pi.sub_apply,mul_sub,mul_one]
  simp_rw [E]
  exact integral_sub hd.integrable (hd.adj_int d.piece A.piece a)

theorem second_slack (A : Candidate a s f) (B : Candidate b r g) (d : Adjoint a s f w) :
    (∫ t, slackD b g w t) = pair w (linear a f (g-f)) + (b-a)*pair w f -
      remainder w (b-a) (g-f) := by
  have hf := axis_left A.start A.piece
  have hd := (axis_left B.start B.piece).sub hf
  have hw := d.piece
  let D := g-f
  let u := b-a
  have et (t : ℝ) : slackD b g w t =
      (w t*linear a f D t + u*(w t*f t)) + (u*(w t*D t) + w t*corr D D t) := by
    by_cases ht : t ∈ Icc s 1
    · have h₁ := hf.expansion hd t
      have h₂ := A.eqn t ht
      rw [add_sub_cancel] at h₁
      change phi g t = phi f t + corr f D t + corr D f t + corr D D t at h₁
      rw [slackD,h₁,linear]
      have h₃ : g t = f t + D t := (add_sub_cancel (f t) (g t)).symm
      rw [h₃,show (1:ℝ) = a*f t+phi f t from h₂.symm]
      unfold u
      ring
    · simp [slackD,d.off t ht]
  have i₁ := hw.linear_int A.piece hd a
  have i₂ := (hw.pair_int A.integrable).const_mul u
  have i₃ := (hw.pair_int hd.integrable).const_mul u
  have i₄ := hw.triple_int hd hd
  have I : Integrable (fun t ↦ w t*linear a f D t + u*(w t*f t)) := i₁.add i₂
  have J : Integrable (fun t ↦ u*(w t*D t) + w t*corr D D t) := i₃.add i₄
  simp_rw [et]
  rw [integral_add I J,integral_add i₁ i₂,integral_add i₃ i₄,
    integral_const_mul,integral_const_mul, remainder,sub_neg_eq_add]
  rfl

theorem mass_identity (A : Candidate a s f) (B : Candidate b r g) (d : Adjoint a s f w) :
    mass b g - mass a f = defect f w * (b-a) + (∫ t, slackP a f g w t) +
      (∫ t, slackD b g w t) + remainder w (b-a) (g-f) := by
  rw [first_slack A B d,second_slack A B d,integral_sub' B.integrable A.integrable]
  change mass b g - mass a f = (1-pair w f)*(b-a) + _ + _ + _
  unfold mass
  ring

theorem Arc.support (data : Arc h v p) (A : Candidate a s f) (B : Candidate b r g)
    (d : Adjoint a s f w) :
    mass a f + defect f w*(b-a) + 0.45*(b-a)^2 ≤ mass b g ∧
    mass b g ≤ mass a f + defect f w*(b-a) + 260*(b-a)^2 := by
  obtain ⟨hl,hu⟩ := data.lower A B d
  obtain ⟨pl,pu⟩ := data.primal A B d
  obtain ⟨dl,du⟩ := data.dual_slack A B d
  have E := mass_identity A B d
  exact ⟨by linarith only [E,hl,pl,dl],by linarith only [E,hu,pu,du,sq_nonneg (b-a)]⟩

theorem Arc.change_defect (data : Arc h v p) (A : Candidate a s f) (B : Candidate b r g)
    (d : Adjoint a s f w) {q : ℝ → ℝ} (e : Adjoint b r g q) (ls : s ≤ r) :
    0.9*(a-b) ≤ defect f w - defect g q ∧ defect f w - defect g q ≤ 520*(a-b) := by
  rcases ls.eq_or_lt with he|hl
  · subst r
    obtain ⟨rfl,rfl⟩ := data.dual.base.unique A B
    have H := (data.dual.exists_unique A).unique d e
    rw [H]
    simp
  have h := (data.slope.ordered A B hl.le).1
  have hp : 0 < a-b := by linarith
  obtain ⟨L,U⟩ := data.support A B d
  obtain ⟨L',U'⟩ := data.support B A e
  constructor
  · apply le_of_mul_le_mul_right _ hp
    linarith only [L,L']
  · apply le_of_mul_le_mul_right _ hp
    linarith only [U,U']

end Ruler170.Stationary
#print axioms Ruler170.Stationary.mass_identity
#print axioms Ruler170.Stationary.Arc.change_defect
