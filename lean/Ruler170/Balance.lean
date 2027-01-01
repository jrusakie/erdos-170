module

public import Ruler170.Fourier
public import Ruler170.Frequency

/-! # The nonnegative slack identity and its budget -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Harmonic
open SparseRulers

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem power_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ power μ t := by unfold power; positivity

omit [IsFiniteMeasure μ] in
theorem recenter (h : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1) : μ.real univ = μ.real (Icc 0 1) := by
  simpa only [restrict_eq_self_of_ae_mem h] using
    measureReal_restrict_apply_univ (μ := μ) (Icc (0:ℝ) 1)

theorem power_zero (μ : Measure ℝ) : power μ 0 = (μ.real univ)^2 := by
  simp [power,re,im,c,d,measureReal_def]

theorem total (hf : Feasible μ) :
    (μ.real (Icc 0 1))^2 = 2 + (fold μ).real univ := by
  have E := exact_power hf 0
  rw [power_zero,recenter (mem_ae_iff.mpr hf.1)] at E
  simpa [box,score,measureReal_def] using E

theorem sum (ν : Measure ℝ) [IsFiniteMeasure ν] (t : ℝ) :
    (∫ x, loss t x ∂ν) = ν.real univ - ∫ x, score t x ∂ν := by
  unfold loss
  rw [integral_sub (integrable_const _) ((good_score t).integrable ν), integral_const,
    smul_eq_mul,mul_one]

theorem shifted (hf : Feasible μ) (t : ℝ) :
    (μ.real (Icc 0 1))^2 - (2-box t) = power μ t + ∫ x, loss t x ∂fold μ := by
  rw [total hf,exact_power hf,sum]
  ring

theorem box_freq : 2-box freq = leech := by
  rw [box, ite_eq_right (by unfold freq; norm_num)]
  rfl

theorem energy (hf : Feasible μ) :
    (μ.real (Icc 0 1))^2 - leech = power μ freq + ∫ x, loss freq x ∂fold μ := by
  rw [← box_freq,shifted hf]

theorem pays (hf : Feasible μ) :
    0 ≤ (∫ x, loss freq x ∂fold μ) ∧
    (∫ x, loss freq x ∂fold μ) ≤ (μ.real (Icc 0 1))^2 - leech :=
  ⟨integral_nonneg (loss_nonneg freq),by rw [energy hf]; exact le_add_of_nonneg_left (power_nonneg ..)⟩

theorem mass_bounds (hf : Feasible μ) (hu : (μ.real (Icc 0 1))^2 ≤ 2.43677664) :
    1.56027794204 ≤ μ.real (Icc 0 1) ∧ μ.real (Icc 0 1) ≤ 1.5610178219 ∧
    leech-2 ≤ (fold μ).real univ ∧ (fold μ).real univ ≤ 0.43677664 ∧
    power μ freq ≤ 0.00230938358 ∧ (∫ x, loss freq x ∂fold μ) ≤ 0.00230938358 := by
  have e := energy hf
  have p := power_nonneg μ freq
  have h := (pays hf).1
  have T := total hf
  have b := bounds.1
  have a : 0 ≤ μ.real (Icc 0 1) := measureReal_nonneg
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · nlinarith only [a,e,p,h,b]
  · nlinarith only [hu]
  all_goals linarith only [e,p,h,hu,T,b]

theorem upper (hf : Feasible μ) (hu : (μ.real (Icc 0 1))^2 ≤ 2.43677664) (t : ℝ) :
    power μ t ≤ box t+0.43677664 := by
  have s := shifted hf t
  have e : 0 ≤ ∫ x, loss t x ∂fold μ := integral_nonneg (loss_nonneg t)
  linarith only [hu,s,e]

theorem lower_of_ratio (hf : Feasible μ) (hu : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    {t r : ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1, loss t x ≤ r * loss freq x) :
    box t + leech - 2 - max (r-1) 0*(2.43677664-leech) ≤ power μ t := by
  have g : (∫ x, loss t x ∂fold μ) ≤ r * ∫ x, loss freq x ∂fold μ := by
    rw [← integral_const_mul]
    exact integral_mono_ae ((good_loss t).integrable _) (((good_loss freq).integrable _).const_mul r)
      ((supported hf).mono fun x hx ↦ h x hx)
  obtain ⟨p,q⟩ := pays hf
  have a := shifted hf t
  have i := mul_le_mul_of_nonneg_right (le_max_left (r-1) 0) p
  have j := mul_le_mul_of_nonneg_left (q.trans (sub_le_sub_right hu leech)) (le_max_right (r-1) 0)
  linarith only [q,a,i,j,g]

end Ruler170.Harmonic
#print axioms Ruler170.Harmonic.lower_of_ratio
