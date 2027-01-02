module

public import Ruler170.FilterCosts

/-! Transformada angular del perfil con inclinación dos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Filtration
open Wide.Kink




def wave (f : ℝ → ℝ) (t : ℝ) := ∫ x, Spectral.phase t x * (f x:ℂ)

theorem wave_int {f : ℝ → ℝ} (h : Integrable f) (t : ℝ) :
    Integrable (fun x ↦ Spectral.phase t x * (f x:ℂ)) :=
  h.ofReal.bdd_mul (c:=1) (by unfold Spectral.phase; fun_prop)
    (ae_of_all _ fun x ↦ (phase_norm t x).le)

theorem wave_plus {f : ℝ → ℝ} (h : Integrable f) (t : ℝ) :
    transform (Borel.plus f) t = wave (fun x ↦ max (f x) 0) t := by
  rw [transform,Borel.plus,integral_withDensity_eq_integral_toReal_smul₀
    h.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal',Complex.real_smul,mul_comm]

theorem wave_factor {f : ℝ → ℝ} (h : Signal f) (t : ℝ) :
    (densityFactor h).multiplier t = wave f t := by
  change transform (Borel.plus f) t - transform (Borel.plus (-f)) t = _
  rw [wave_plus h.first,wave_plus h.first.neg,wave,wave]
  simp only [Pi.neg_apply]
  rw [← integral_sub (wave_int h.first.pos_part t) (wave_int h.first.neg_part t)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [← mul_sub,← Complex.ofReal_sub]
  rcases le_total 0 (f x) with a|a
  · rw [max_eq_left a,max_eq_right (neg_nonpos.mpr a),sub_zero]
  rw [max_eq_right a,max_eq_left (neg_nonneg.mpr a),zero_sub,neg_neg]

def intensity (n : Pair) (t : ℝ) := ∑ i, ‖wave (tilted 2 (n i)) t‖^2

def Leakage (n : Pair) (v : ℝ) : Prop :=
  ∀ t, √0.95 < Spectral.span v t →
    0.556406*(intensity n t * deficit v t) ≤ 0.1*v

namespace Valid
variable {n : Pair} (s : Valid n)

theorem gain (t : ℝ) : Spectral.gain s.profiles.T t = intensity n t := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖(phased 2 (s.shape i).factor (s.shape i).fits).multiplier t‖^2 = _
  rw [(s.shape i).phase,wave_factor]

theorem loss {v : ℝ} (p : 0 ≤ v) (e : Leakage n v) :
    LossCap s.profiles v (0.1*v) := by
  intro t
  rw [s.gain]
  rcases le_or_gt (Spectral.span v t) (√0.95) with h|h
  · have u : √0.95 ≤ π/2 := by
      exact (Real.sqrt_le_iff.mpr (show (0:ℝ) ≤ 1 ∧ 0.95 ≤ 1^2 from
        by norm_num)).trans (by linarith only [Real.pi_gt_three])
    rw [deficit,flat,Spectral.base,min_eq_left h,min_eq_left (h.trans u),sub_self,
      mul_zero,mul_zero]
    positivity
  exact e t h

end Valid

end Filtration

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Filtration.wave_factor
#check @Filtration.Valid.gain
#check @Filtration.Valid.loss
#print axioms Filtration.wave_factor
#print axioms Filtration.Valid.gain
#print axioms Filtration.Valid.loss
