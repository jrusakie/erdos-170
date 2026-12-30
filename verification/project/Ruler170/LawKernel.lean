module

public import Ruler170.LawOdd

/-! El cuadrado del filtro como integral doble contra una densidad común. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Law
open Wide.Kink

/-- Sólo K ha de tener densidad aquí. Las dos medidas de cada factor pueden tener átomos. -/
structure Density (k : Tilt) (κ : ℝ → ℝ) : Prop where
  regular : Signal κ
  even : ∀ t, κ (-t) = κ t
  action : ∀ g, Good g → (∫ x, g x ∂k.K) = ∫ x, κ x * g x

def energy (κ f : ℝ → ℝ) := ∫ x, ∫ y, f x * f y * κ (x-y)

variable {k : Tilt} {κ f : ℝ → ℝ}

theorem plain_energy (p : Profiles k) (s : Signal f) :
    Shares.power (products p.N f) = ∫ z, autocorr f z ∂k.K := by
  rw [p.plain (autocorr f) (overlap_good s.first s.good),Shares.power]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Wide.at_zero]
  simpa only [zero_add,products] using s.square (p.N i) 0

theorem double_int (a : Good κ) (s : Signal f) :
    Integrable (fun z : ℝ × ℝ ↦ f z.1 * f z.2 * κ (z.1-z.2)) (volume.prod volume) := by
  obtain ⟨C,c⟩ := a.bdd
  exact (s.first.mul_prod s.first).mul_bdd (c := C)
    (a.meas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (c _))

theorem density_energy (p : Profiles k) (a : Density k κ) (s : Signal f) :
    Shares.power (products p.N f) = energy κ f := by
  have E : Integrable (fun z : ℝ × ℝ ↦ κ z.1 * f z.2 * f (z.2+z.1)) (volume.prod volume) := by
    obtain ⟨C,c⟩ := s.good.bdd
    exact (a.regular.first.mul_prod s.first).mul_bdd (c := C)
      (s.good.meas.comp (measurable_snd.add measurable_fst)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (c _))
  rw [plain_energy p s,a.action (autocorr f) (overlap_good s.first s.good)]
  simp only [autocorr,← integral_const_mul,← mul_assoc]
  rw [integral_integral_swap (f := fun z x ↦ κ z * f x * f (x+z)) E,energy]
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_add_left_eq_self (fun y ↦ f x * f y * κ (x-y)) x]
  apply integral_congr_ae
  filter_upwards with z
  rw [show x-(x+z) = -z by ring,a.even]
  ring

theorem reflect_energy (a : Good κ) (s : Signal f) (j : ∀ᵐ x, f (-x) = -f x) :
    2 * energy κ f =
      ∫ x, ∫ y, f x * f y * (κ (x-y)-κ (x+y)) := by
  unfold energy
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have I (b : ℝ → ℝ) (m : Measurable b) :
      Integrable (fun y ↦ f x * f y * κ (b y)) := by
    obtain ⟨C,c⟩ := a.bdd
    exact (s.first.const_mul (f x)).mul_bdd (c := C)
      (a.meas.comp m).aestronglyMeasurable
      (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (c _))
  have J : (∫ y, f x * f y * κ (x+y)) = -(∫ y, f x * f y * κ (x-y)) := by
    rw [← integral_neg_eq_self (fun y ↦ f x * f y * κ (x+y)) volume,← integral_neg]
    apply integral_congr_ae
    filter_upwards [j] with y hy
    rw [hy,← sub_eq_add_neg]
    ring
  simp only [mul_sub]
  rw [integral_sub (I (fun y ↦ x-y) (measurable_const.sub measurable_id)) (I (fun y ↦ x+y) (measurable_const.add measurable_id)),J]
  ring

end Law

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Law.plain_energy
#check @Law.double_int
#check @Law.density_energy
#check @Law.reflect_energy
#print axioms Law.plain_energy
#print axioms Law.double_int
#print axioms Law.density_energy
#print axioms Law.reflect_energy
