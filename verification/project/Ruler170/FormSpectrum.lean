module

public import Ruler170.FormCore

/-!
# Two scalar functionals on a single signal

These are the fixed Fourier multiplier and the directed correlation.
Both are integrated on the original variables with the stated units.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares

def frequency (f : ℝ → ℝ) :=
  ∫ t, Spectral.power f t * flat 0.0000163 (Spectral.scale t)

def paired (b : ℝ) (f : ℝ → ℝ) :=
  ∫ z, exp (-2*z) * autocorr f z ∂Split.base b

variable {F : Signals} (h : Valid F)

theorem one_int {f : ℝ → ℝ} (a : Signal f) :
    Integrable fun t ↦ Spectral.power f t * flat 0.0000163 (Spectral.scale t) := by
  obtain ⟨C,c⟩ := (flat_good 0.0000163).bdd
  exact a.regular.power.mul_bdd (c := C)
    ((flat_good _).meas.comp (by unfold Spectral.scale; fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (c _))

theorem corr_int {f : ℝ → ℝ} (a : Signal f) (b : ℝ) :
    Integrable (fun z ↦ exp (-2*z)*autocorr f z) (Split.base b) := by
  have B : Good (autocorr f) := overlap_good a.first a.good
  have E : IntegrableOn (fun z : ℝ ↦ exp (-2*z)) (Icc b 1) :=
    Continuous.integrableOn_Icc (by fun_prop)
  obtain ⟨C,c⟩ := B.bdd
  exact E.mul_bdd (c := C) B.meas.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (c _))

include h

theorem level_sum : level (distribution F) = ∑ i, frequency (F i) := by
  rw [level,spectral_integral (fun i ↦ (h i).regular) (flat_good _).meas]
  simp only [strength,Finset.sum_mul,frequency]
  exact integral_finsetSum _ fun i _ ↦ one_int (h i)

theorem pair_sum (b : ℝ) : Spectral.pair b (distribution F) = ∑ i, paired b (F i) := by
  simp only [Spectral.pair,damp,spectral_wave (fun i ↦ (h i).regular),Finset.mul_sum,paired]
  exact integral_finsetSum _ fun i _ ↦ corr_int (h i) b

end Ruler170.Forms
#print axioms Ruler170.Forms.level_sum
#print axioms Ruler170.Forms.pair_sum
