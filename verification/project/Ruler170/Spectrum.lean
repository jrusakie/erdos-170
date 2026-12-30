module

public import Ruler170.Hyperbolic

/-!
# Frequency comparison for a positive finite spectral distribution

The distribution is the sum of the spectral measures of the weighted
components. Neither a density nor a bound on the number of components is
needed for this implication.
-/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Spectral
open Ruler170.Borel Windows Reduction Harmonic Ruler170.Dual

def wave (σ : Measure ℝ) (z : ℝ) := ∫ t, score t z ∂σ
def level (σ : Measure ℝ) := ∫ t, flat 0.0000163 t ∂σ
def loss (v : ℝ) (σ : Measure ℝ) := ∫ t, deficit v t ∂σ
def shifted (μ σ : Measure ℝ) := ∫ z, cosh (2*z)*wave σ z ∂kernel μ

theorem sq_cos (t : ℝ) : |cos t ^2| ≤ 1 := by
  rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (abs_cos_le_one _) 2).trans_eq (one_pow _)

theorem base_good (v : ℝ) : Good (base v) :=
  ⟨by unfold base span; fun_prop,1,fun t ↦ sq_cos _⟩

theorem flat_good (v : ℝ) : Good (flat v) :=
  ⟨by unfold flat span; fun_prop,1,fun t ↦ sq_cos _⟩

theorem flat_mono {v w : ℝ} (p : v ≤ w) (t : ℝ) : flat w t ≤ flat v t := by
  have E : √(0.95:ℝ) ≤ π/2 := by
    have H : √(0.95:ℝ) ≤ 1 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    linarith only [H,pi_gt_three]
  have z (y : ℝ) : 0 ≤ min (span y t) (√0.95) := by unfold span; positivity
  have b : min (span v t) (√0.95) ≤ min (span w t) (√0.95) :=
    min_le_min (mul_le_mul_of_nonneg_right (sqrt_le_sqrt p) (abs_nonneg t)) le_rfl
  have k := (min_le_right (span w t) _).trans E
  have c := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [z w,pi_pos]) k
  exact pow_le_pow_left₀ c
    (cos_le_cos_of_nonneg_of_le_pi (z v) (k.trans (half_le_self pi_pos.le)) b) _

variable {μ σ : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure σ]

theorem wave_bound (σ : Measure ℝ) [IsFiniteMeasure σ] (z : ℝ) :
    |wave σ z| ≤ σ.real univ := by
  rw [wave,← Real.norm_eq_abs]
  simpa only [one_mul] using norm_integral_le_of_norm_le_const
    (μ := σ) (f := fun t ↦ score t z) (Eventually.of_forall fun t ↦
      (Real.norm_eq_abs _).trans_le (abs_cos_le_one (t*z)))

theorem wave_good (σ : Measure ℝ) [IsFiniteMeasure σ] : Good (wave σ) := by
  have m : StronglyMeasurable (fun z : ℝ × ℝ ↦ score z.2 z.1) := by unfold score; fun_prop
  exact ⟨m.integral_prod_right'.measurable,_,wave_bound σ⟩

theorem swap (μ σ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure σ] :
    (∫ z, wave σ z ∂μ) = ∫ t, wave μ t ∂σ := by
  have E : Integrable (Function.uncurry (fun z t ↦ score t z)) (μ.prod σ) := by
    apply Integrable.mono' (integrable_const 1)
    · unfold Function.uncurry score
      fun_prop
    exact Eventually.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le (abs_cos_le_one _)
  unfold wave
  rw [integral_integral_swap E]
  exact integral_congr_ae (Eventually.of_forall fun t ↦
    integral_congr_ae (Eventually.of_forall fun z ↦ congrArg cos (mul_comm t z)))

theorem mean_floor (ha : 0 < initial μ) (hc : variance μ ≤ 0.0000163)
    (σ : Measure ℝ) [IsFiniteMeasure σ] :
    level σ - loss (variance μ) σ ≤ ∫ z, wave σ z ∂kernel μ := by
  have i : Integrable (deficit (variance μ)) σ :=
    ((flat_good _).sub (base_good _)).integrable _
  rw [swap,level,loss,← integral_sub ((flat_good _).integrable _) i]
  refine integral_mono (((flat_good _).integrable _).sub i) ((wave_good _).integrable _) ?_
  intro t
  change flat 0.0000163 t-deficit (variance μ) t ≤ _
  have E : wave (kernel μ) t = ∫ z, score t z ∂kernel μ := by
    exact integral_congr_ae (Eventually.of_forall fun z ↦ congrArg cos (mul_comm z t))
  rw [E,deficit]
  linarith only [flat_mono hc t,cosine_floor ha t]

end Ruler170.Spectral
#print axioms Ruler170.Spectral.mean_floor
