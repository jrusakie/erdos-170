module

public import Ruler170.ShareContour

/-!
# Pairing the actual components with their two coefficients

The reversal in the lower part uses symmetry of K. No symmetry of
the tilted measure H is needed or assumed.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

namespace Profiles
variable {k : Tilt} (p : Profiles k) (s : Setting) (f g : Test)

theorem first_dot (i : Fin 2) :
    dot (s.components p.T i) (p.low s f i) = (p.N i).pairing (overlap s.D f.val) := by
  have E : Signal s.D := ⟨⟨s.piece.meas,s.piece.bdd⟩,s.piece.integrable⟩
  have C : (p.N i).pairing (overlap s.D f.val) =
      dot ((p.N i).apply s.D) ((p.N i).apply f.val) :=
    (factor_dot _ _ E (good f)).symm
  rw [C]
  apply integral_congr_ae
  filter_upwards with t
  by_cases a : t ∈ interval s p.width
  · rw [p.first,low,indicator_of_mem a]
    have h := (sqrt_pos_of_pos (weight_pos s.b t)).ne'
    rw [mul_mul_mul_comm,mul_inv_cancel₀ h,one_mul]
  rw [p.confined_to s i a,p.vanish s i a,zero_mul,zero_mul]

theorem second_dot (i : Fin 2) :
    dot (s.components p.T i) (p.high s g i) =
      cross (p.P i) (p.N i) (overlap s.source g.val) := by
  have E : Signal s.source := ⟨s.source_good,s.source_piece.integrable⟩
  rw [← factor_dot _ _ E (good g)]
  apply integral_congr_ae
  filter_upwards with t
  rw [p.second]
  by_cases a : t ∈ interval s p.width
  · rw [high,indicator_of_mem a]
    ring
  rw [p.confined_to s i a,zero_mul,mul_zero,zero_mul]

theorem lower_sum : pairing (s.components p.T) (p.low s f) = read (mean k.K f) s.R := by
  have a : Signal s.D := ⟨⟨s.piece.meas,s.piece.bdd⟩,s.piece.integrable⟩
  have b := overlap_good a.first (good f)
  have c := integral_map (μ := k.K) measurable_neg.aemeasurable b.meas.aestronglyMeasurable
  rw [k.symm] at c
  have r := a.right k.K (good f) 0
  simp only [zero_sub,overlap,add_zero] at r
  simp only [pairing,p.first_dot,← p.plain _ b]
  rw [c]
  refine r.symm.trans (Eq.trans ?_ (signed_read s.D a.first (mean k.K f)).symm)
  apply integral_congr_ae
  filter_upwards with t
  rw [mean_apply]
  rfl

theorem upper_sum : pairing (s.components p.T) (p.high s g) =
    dot (mean k.H s.sourceTest).val g.val := by
  have a : Signal s.source := ⟨s.source_good,s.source_piece.integrable⟩
  have b := overlap_good a.first (good g)
  have r : (mean k.H s.sourceTest).val = spread k.H s.source := funext (mean_apply _ _)
  rw [r,left_dot k.H a (good g),p.mixed _ (Or.inl b)]
  exact Finset.sum_congr rfl fun i _ ↦ p.second_dot s g i

theorem expansion : pairing (s.components p.T) (p.contour s f g) =
    read (mean k.K f) s.R + dot (mean k.H s.sourceTest).val g.val := by
  rw [← p.lower_sum s f,← p.upper_sum s g]
  unfold pairing
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ dot_add (s.valid _ i) (p.low_valid s f i) (p.high_valid s g i)

end Profiles
end Ruler170.Shares
#print axioms Ruler170.Shares.Profiles.expansion
