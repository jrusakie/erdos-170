module

public import Ruler170.Envelope

/-! # Convolving the signal with finite measures, including point masses -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Spectral
open Ruler170.Borel

structure Signal (f : ℝ → ℝ) : Prop where
  good : Good f
  first : Integrable f

variable {f g : ℝ → ℝ}

theorem Signal.regular (h : Signal f) : Regular f := by
  obtain ⟨C,c⟩ := h.good.bdd
  have E := h.first.mul_bdd (c := C) h.good.meas.aestronglyMeasurable
    (ae_of_all _ fun t ↦ (Real.norm_eq_abs _).trans_le (c t))
  exact ⟨h.first,by simpa only [pow_two] using E⟩

theorem Signal.sub (h : Signal f) (p : Signal g) : Signal (f-g) :=
  ⟨h.good.sub p.good,h.first.sub p.first⟩

def spread (μ : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ t, f (x-t) ∂μ

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

theorem Signal.join (h : Signal f) :
    Integrable (fun z : ℝ × ℝ ↦ f (z.1-z.2)) (volume.prod μ) := by
  have m := (h.good.meas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    (μ := (volume : Measure ℝ).prod μ)
  refine (integrable_prod_iff' m).mpr ⟨ae_of_all _ (fun y ↦ h.first.comp_sub_right y),?_⟩
  change Integrable (fun t ↦ ∫ x, ‖f (x-t)‖) μ
  simp_rw [integral_sub_right_eq_self (fun x ↦ ‖f x‖)]
  exact integrable_const _

theorem Signal.smeared (h : Signal f) : Signal (Spectral.spread μ f) := by
  let q : Test := ⟨f,h.good⟩
  have e : Spectral.spread μ f = (mean μ q).val := funext fun x ↦ (mean_apply μ q x).symm
  exact ⟨e.symm ▸ Borel.good (mean μ q),(h.join μ).integral_prod_left⟩

theorem Signal.product (h : Signal f) (p : Good g) (z : ℝ) :
    Integrable (fun t ↦ f t * g (t+z)) := by
  obtain ⟨C,c⟩ := p.bdd
  exact h.first.mul_bdd (c := C) (p.meas.comp
    (measurable_id.add measurable_const)).aestronglyMeasurable
    (ae_of_all _ fun t ↦ (Real.norm_eq_abs _).trans_le (c _))

def overlap (f g : ℝ → ℝ) (z : ℝ) := ∫ t, f t * g (t+z)

theorem overlap_swap (f g : ℝ → ℝ) (z : ℝ) : overlap f g z = overlap g f (-z) := by
  unfold overlap
  rw [← integral_add_right_eq_self (fun x ↦ g x*f (x + -z)) z]
  simp [mul_comm]

theorem Signal.right (h : Signal f) (p : Good g) (z : ℝ) :
    overlap f (spread μ g) z = ∫ y, overlap f g (z-y) ∂μ := by
  have I : Integrable (Function.uncurry (fun t y ↦ f t * g (t+z-y))) (volume.prod μ) := by
    obtain ⟨C,c⟩ := p.bdd
    refine (h.first.comp_fst μ).mul_bdd (c := C) ?_ ?_
    · exact (p.meas.comp ((measurable_fst.add measurable_const).sub
        measurable_snd)).aestronglyMeasurable
    exact ae_of_all _ fun a ↦ (Real.norm_eq_abs _).trans_le (c _)
  simp only [overlap,spread,← integral_const_mul]
  rw [integral_integral_swap I]
  simp only [add_sub_assoc]

theorem Signal.left (h : Signal f) (p : Signal g) (z : ℝ) :
    overlap (spread μ f) g z = ∫ y, overlap f g (z+y) ∂μ := by
  rw [overlap_swap,p.right μ h.good]
  apply integral_congr_ae
  filter_upwards with y
  rw [overlap_swap g,neg_sub,sub_neg_eq_add,add_comm]

end Ruler170.Spectral
#print axioms Ruler170.Spectral.Signal.left
