module

public import Ruler170.RootIntervals

/-! # The cosine-arch loss on a restricted measure -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Harmonic
open SparseRulers Ruler170.Dual

def budget (a : ℝ) := 2.43677664-leech + 2*(a - sin (freq*a)/freq)

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a w : ℝ}

theorem even_loss (t x : ℝ) : loss t |x| = loss t x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  simp [abs_of_nonpos h,loss,score]

omit [IsFiniteMeasure ν] in
theorem subcorr (h : ν ≤ μ) (k : ∀ᵐ x ∂ν, x ∈ Icc 0 a) :
    correlation ν ≤ (correlation μ).restrict (Icc (-a) a) := by
  have E : ∀ᵐ x ∂correlation ν, x ∈ Icc (-a) a := by
    apply ae_map_iff (by fun_prop) (by exact measurableSet_Icc) |>.mpr
    filter_upwards [quasiMeasurePreserving_fst.ae k,quasiMeasurePreserving_snd.ae k] with z l r
    change z.1 ∈ Icc 0 a at l
    change z.2 ∈ Icc 0 a at r
    exact ⟨by linarith [l.2,r.1],by linarith [l.1,r.2]⟩
  have F : correlation ν ≤ correlation μ := map_mono (prod_mono h h) (by fun_prop)
  exact (restrict_eq_self_of_ae_mem E).symm.le.trans (restrict_mono_measure F _)

theorem loss_interval (l : 0 ≤ a) :
    (∫ x in Icc (-a) a, loss freq x) = 2*(a - sin (freq*a)/freq) := by
  have S : (∫ x in Icc (-a) a, score freq x) = 2*sin (freq*a)/freq := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (neg_le_self l)]
    unfold score
    rw [intervalIntegral.integral_comp_mul_left cos freq_pos.ne',integral_cos,mul_neg,
      sin_neg,smul_eq_mul]
    ring
  unfold loss
  rw [integral_sub (integrable_const _) ((good_score freq).integrable _),S,setIntegral_const,
    volume_real_Icc_of_le (neg_le_self l),smul_eq_mul]
  ring

theorem loss_budget (hf : Feasible μ) (hu : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    (l : 0 ≤ a) (u : a ≤ 1) :
    (∫ x in Icc (-a) a, loss freq x ∂correlation μ) ≤ budget a := by
  have H := (pays hf).2.trans (sub_le_sub_right hu leech)
  rw [fold,integral_map (by fun_prop) (good_loss freq).meas.aestronglyMeasurable] at H
  simp_rw [even_loss] at H
  have sub : Icc (-a) a ⊆ Icc (-1:ℝ) 1 := Icc_subset_Icc (neg_le_neg u) u
  rw [← balance hf,restrict_add,restrict_restrict_of_subset sub,
    integral_add_measure ((good_loss freq).integrable _) ((good_loss freq).integrable _),
    loss_interval l]
  exact add_le_add_left (integral_mono_measure restrict_le_self
    (ae_of_all _ (loss_nonneg freq)) ((good_loss freq).integrable (slack μ)) |>.trans H) _

theorem corr_mass (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (correlation μ).real univ = (μ.real univ)^2 := by
  simpa only [score,zero_mul,cos_zero,integral_const,smul_eq_mul,mul_one,power_zero] using
    real_power μ 0

theorem ratio_nonneg (w : ℝ) : 0 ≤ ratio w := by
  unfold ratio
  split_ifs
  · exact div_nonneg (sub_nonneg.mpr (cos_le_one _)) (sub_nonneg.mpr (cos_le_one _))
  exact sq_nonneg _

theorem restrict_power (hf : Feasible μ) (hu : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    (h : ν ≤ μ) (k : ∀ᵐ x ∂ν, x ∈ Icc 0 a) (l : 0 ≤ a) (u : a ≤ 1) (p : 0 < w) :
    (ν.real univ)^2 - power ν w ≤ ratio w*budget a := by
  have R := subcorr h k
  let v := (correlation μ).restrict (Icc (-a) a)
  have f : (∫ x, loss w x ∂v) ≤ ∫ x, ratio w * loss freq x ∂v := by
    refine integral_mono_ae ((good_loss w).integrable _) (((good_loss freq).integrable _).const_mul _) ?_
    have e : ∀ᵐ x ∂v, x ∈ Icc (-a) a := ae_restrict_mem measurableSet_Icc
    filter_upwards [e] with x hx
    simpa only [even_loss] using ratio_bound p (show |x| ∈ Icc (0:ℝ) 1 from
      ⟨abs_nonneg _, (abs_le.mpr hx).trans u⟩)
  rw [integral_const_mul] at f
  rw [← corr_mass,← real_power,← sum]
  exact ((integral_mono_measure R (ae_of_all _ (loss_nonneg w))
    ((good_loss w).integrable _)).trans f).trans
      (mul_le_mul_of_nonneg_left (loss_budget hf hu l u) (ratio_nonneg _))

end Ruler170.Harmonic
#print axioms Ruler170.Harmonic.restrict_power
