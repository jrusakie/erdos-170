module

public import Ruler170.DriftSeven

/-! El precio de Fourier del exceso, incluidos los átomos en ambos cortes. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Localization.Drift
open SparseRulers Ruler170.Windows Ruler170.Reduction Ruler170.Harmonic

open Ruler170.Dual

/-- El redondeo en 0.16 no sirve para una cota inferior. -/
theorem loss_rounding : loss freq 0.16 < 0.2475 := by
  let x := freq * 0.16 / 8
  have p : 0 ≤ x := by norm_num [x,freq]
  have q : x ≤ 1 := by norm_num [x,freq]
  have s : sin x ≤ 0.089747281 := by
    have H := sin_bound ((abs_of_nonneg p).trans_le q)
    rw [abs_of_nonneg p] at H
    exact le_trans (show sin x ≤ x-x^3/6+x^5/100 by linarith only [(abs_le.mp H).2])
      (by norm_num [x,freq])
  have t := sin_nonneg_of_nonneg_of_le_pi p (by linarith only [q,pi_gt_three])
  have e : 0.983890851 ≤ cos (2*x) := by
    rw [cos_two_mul_eq_one_sub]
    linarith only [pow_le_pow_left₀ t s 2]
  have f : 0.936082413 ≤ cos (2*(2*x)) := by
    rw [cos_two_mul]
    linarith only [pow_le_pow_left₀ (by norm_num) e 2]
  rw [loss,score,show freq*0.16 = 2*(2*(2*x)) by unfold x; ring,cos_two_mul]
  linarith only [pow_le_pow_left₀ (by norm_num) f 2]

/-- La cota inferior del seno en la mitad del ángulo sólo se usa en el extremo izquierdo. -/
theorem loss_floor {t y x : ℝ} (t0 : 0 ≤ t) (y0 : 0 ≤ y)
    (lo : y ≤ freq*t/2 - (freq*t/2)^3/6) (hi : 2*y^2 ≤ 1)
    (h : x ∈ Icc t 1) : 2*y^2 ≤ loss freq x := by
  by_cases a : freq*x ≤ π
  · have c := cos_le_cos_of_nonneg_of_le_pi (mul_nonneg freq_pos.le t0) a
      (mul_le_mul_of_nonneg_left h.1 freq_pos.le)
    have s := lo.trans (sin_ge_sub_cube (div_nonneg (mul_nonneg freq_pos.le t0) (by norm_num)))
    unfold loss score
    linarith only [c,Harmonic.shift (freq*t),pow_le_pow_left₀ y0 s 2]
  have c : cos (freq*x) ≤ cos freq := by
    rw [← cos_sub_two_pi (freq*x),← cos_sub_two_pi freq,
      ← cos_neg (freq*x-2*π),← cos_neg (freq-2*π)]
    apply cos_le_cos_of_nonneg_of_le_pi
    · linarith only [band.2.1]
    · linarith only [a]
    linarith only [mul_le_of_le_one_right freq_pos.le h.2]
  unfold loss score
  linarith only [hi,c,cosine.2]

theorem loss_support {x : ℝ} (h : x ∈ Icc (0.16019:ℝ) 1) :
    0.24799 ≤ loss freq x :=
  le_trans (by norm_num) (loss_floor (y := 0.35213) (by norm_num) (by norm_num)
    (by norm_num [freq]) (by norm_num) h)

theorem loss_later {x : ℝ} (h : x ∈ Icc (0.20:ℝ) 1) :
    0.37709 ≤ loss freq x :=
  le_trans (by norm_num) (loss_floor (y := 0.43422) (by norm_num) (by norm_num)
    (by norm_num [freq]) (by norm_num) h)

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {b : ℝ}

theorem spill_power (hf : Feasible μ) (hb : 0 < b) :
    power μ freq + 2*(∫ x, loss freq x ∂overflow μ b) ≤ (μ.real (Icc 0 1))^2 - leech := by
  rw [energy hf]
  have k := integral_mono_measure (both_sides hf hb) (ae_of_all _ (loss_nonneg freq))
    ((good_loss freq).integrable _)
  rw [integral_add_measure ((good_loss freq).integrable _) ((good_loss freq).integrable _),
    integral_map measurable_neg.aemeasurable (good_loss freq).meas.aestronglyMeasurable] at k
  have e (x : ℝ) : loss freq (-x) = loss freq x := by simp [loss,score]
  simp_rw [e] at k
  rw [fold, integral_map (by fun_prop) (good_loss freq).meas.aestronglyMeasurable]
  simp_rw [even_loss]
  linarith only [k]

theorem spill_joint (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    (hb : 0.16019 ≤ b) :
    power μ freq + 2*(0.24799*(overflow μ b).real univ +
      0.12910*(overflow μ b).real (Icc 0.20 1)) ≤ 0.002309383578 := by
  let T := Icc (0.20:ℝ) 1
  have b0 : 0 < b := by linarith
  have t : Integrable (T.indicator (fun _ ↦ (1:ℝ))) (overflow μ b) :=
    (integrable_const _).indicator measurableSet_Icc
  have a : ∀ᵐ x ∂overflow μ b, x ∈ Icc b 1 :=
    ae_mono (overflow_le hf b0) (ae_restrict_mem measurableSet_Icc)
  have m : (∫ x, 0.24799 + 0.12910*T.indicator (fun _ ↦ (1:ℝ)) x ∂overflow μ b) ≤
      ∫ x, loss freq x ∂overflow μ b := by
    apply integral_mono_ae ((integrable_const _).add (t.const_mul _))
      ((good_loss freq).integrable _)
    filter_upwards [a] with x hx
    change 0.24799 + 0.12910*T.indicator (fun _ ↦ (1:ℝ)) x ≤ loss freq x
    by_cases w : x ∈ T
    · rw [indicator_of_mem w]
      linarith only [loss_later w]
    rw [indicator_of_notMem w,mul_zero,add_zero]
    exact loss_support ⟨hb.trans hx.1,hx.2⟩
  have et : (∫ x, T.indicator (fun _ ↦ (1:ℝ)) x ∂overflow μ b) = (overflow μ b).real T :=
    integral_indicator_one measurableSet_Icc
  rw [integral_add (integrable_const _) (t.const_mul _),integral_const,smul_eq_mul,
    integral_const_mul,et] at m
  unfold T at m
  linarith only [spill_power hf b0,m,hc,bounds.1]

theorem spill_mass (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    (hb : 0.16019 ≤ b) (low : 0.621922674 ≤ initial μ) :
    excessMass μ b ≤ 0.007487 ∧ (overflow μ b).real (Icc 0.20 1) / initial μ ≤ 0.004924 := by
  have h := spill_joint hf hc hb
  have m : (overflow μ b).real (Icc 0.20 1) ≤ (overflow μ b).real univ :=
    measureReal_mono (subset_univ _)
  have z : 0 ≤ (overflow μ b).real (Icc 0.20 1) := measureReal_nonneg
  have p : 0 < initial μ := by linarith only [low]
  unfold excessMass
  constructor <;> apply (div_le_iff₀ p).mpr <;>
    linarith only [h,power_nonneg μ freq,m,z,low]

end Ruler170.Localization.Drift
open Ruler170.Localization.Drift
#check @loss_rounding
#check @spill_power
#check @spill_joint
#check @spill_mass
#print axioms loss_rounding
#print axioms spill_power
#print axioms spill_joint
#print axioms spill_mass
