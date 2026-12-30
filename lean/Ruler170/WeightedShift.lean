module

public import Ruler170.Factorization
public import Ruler170.SingleWave

/-! # The translated read-out on the original residual -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Borel
open Ruler170.Spectral

theorem root_shift (b t z : ℝ) :
    √(weight b (t-z)) = exp (-2*z) * √(weight b t) := by
  have E : weight b (t-z) = exp (-2*z)^2 * weight b t := by
    unfold weight
    rw [sq,← exp_add,mul_left_comm,← exp_add]
    congr 2
    ring
  rw [E,sqrt_mul (sq_nonneg _),sqrt_sq (exp_pos _).le]

namespace Setting

variable (s : Setting)

theorem signal : Signal s.baseSignal :=
  ⟨⟨s.signal_piece.meas,s.signal_piece.bdd⟩,s.signal_piece.integrable⟩

theorem comparison (t z : ℝ) : s.D t * s.source (t-z) =
    exp (-2*z)*(s.baseSignal t * s.baseSignal (t-z)) := by
  rw [source,baseSignal,baseSignal]
  nth_rw 1 [← sq_sqrt (weight_pos s.b (t-z)).le]
  rw [root_shift]
  ring

theorem at_lag (z : ℝ) :
    (∫ t, s.D t * s.source (t-z)) = exp (-2*z)* autocorr s.baseSignal z := by
  have q : autocorr s.baseSignal z = autocorr s.baseSignal (-z) :=
    overlap_swap s.baseSignal s.baseSignal z
  rw [q,autocorr,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [s.comparison,sub_eq_add_neg t]

theorem lag_mean (k : Tilt) (z : ℝ) :
    read (shift z (mean k.H s.sourceTest)) s.R =
      exp (-2*z)*(∫ y, exp (-2*y)*autocorr s.baseSignal (z+y) ∂k.H) := by
  have I : Integrable (Function.uncurry (fun t y ↦ s.D t * s.source (t-z-y)))
      (volume.prod k.H) := by
    obtain ⟨C,c⟩ := s.source_piece.bdd
    refine (s.piece.integrable.comp_fst k.H).mul_bdd (c := C) ?_ ?_
    · exact (s.source_piece.meas.comp ((measurable_fst.sub measurable_const).sub
        measurable_snd)).aestronglyMeasurable
    exact ae_of_all _ fun a ↦ (Real.norm_eq_abs _).trans_le (c _)
  refine (signed_read s.D s.piece.integrable (shift z (mean k.H s.sourceTest))).trans ?_
  change (∫ t, s.D t * (mean k.H s.sourceTest).val (t-z)) = _
  simp only [mean_apply,← integral_const_mul]
  change (∫ t, ∫ y, s.D t * s.source (t-z-y) ∂k.H) = _
  rw [integral_integral_swap I]
  apply integral_congr_ae
  filter_upwards with y
  simp only [sub_sub,s.at_lag,mul_add,exp_add,mul_assoc]

theorem lag_wave {k : Tilt} {M : Factors} (c : Matches M k.H)
    (u : Smoothed s) (l : u.L = mean k.H s.sourceTest) :
    u.Wave (distribution (products M s.baseSignal)) := by
  intro z
  have A : Continuous (autocorr s.baseSignal) :=
    s.signal_piece.continuous_corr s.signal_piece.integrable
  have R (i : Fin 2) : Regular (products M s.baseSignal i) := (s.signal.apply (M i)).regular
  rw [l,s.lag_mean k,c.correlation s.signal A,damp,spectral_wave R]

end Setting
end Ruler170.Borel
#print axioms Ruler170.Borel.Setting.lag_wave
