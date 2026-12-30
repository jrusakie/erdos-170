module

public import Ruler170.FilterPair

/-! Construcción de las medidas del filtro a partir de dos desigualdades de densidades. -/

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

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact



open scoped NNReal ENNReal

theorem positive_action {f : ℝ → ℝ} (s : Signal f) (p : ∀ t, 0 ≤ f t)
    {g : ℝ → ℝ} (u : Good g) :
    (∫ x, g x ∂Borel.plus f) = ∫ x, f x * g x := by
  have E := signed_read f s.first ⟨g,u⟩
  rw [positive_eq s.first p,Borel.evaluate] at E
  exact E

theorem density_probability {f : ℝ → ℝ} (s : Signal f) (p : ∀ t, 0 ≤ f t)
    (m : (∫ x, f x) = 1) : IsProbabilityMeasure (Borel.plus f) := by
  have := Borel.finite s.first
  have H := positive_action s p (Good.const 1)
  simp only [integral_const,smul_eq_mul,mul_one,m] at H
  exact ⟨(ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
    (H.trans ENNReal.toReal_one.symm)⟩

theorem density_order {f g : ℝ → ℝ} (s : Signal g)
    (p : ∀ t, f t ≤ 1.3*g t) : Borel.plus f ≤ (1.3:ℝ≥0) • Borel.plus g := by
  change Borel.plus f ≤ (↑(1.3:ℝ≥0):ℝ≥0∞) • Borel.plus g
  rw [Borel.plus,Borel.plus,← withDensity_smul _ s.good.meas.ennreal_ofReal]
  apply withDensity_mono
  filter_upwards with t
  refine (ENNReal.ofReal_le_ofReal (p t)).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1.3),Pi.smul_apply,smul_eq_mul]
  have E : ENNReal.ofReal 1.3 = (↑(1.3:ℝ≥0):ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    norm_num
  rw [E]

structure Valid (n : Pair) : Prop where
  shape : ∀ i, Shape (n i)
  norm : squareMass n = 1
  sign : ∀ t, 0 ≤ kernel n 4 t
  upper : ∀ t, kernel n 4 t ≤ 1.3*kernel n 0 t

namespace Valid
variable {n : Pair} (s : Valid n)

include s in
theorem nonneg (t : ℝ) : 0 ≤ kernel n 0 t := by
  linarith only [s.sign t,s.upper t]

def filter : Tilt where
  K := Borel.plus (kernel n 0)
  law := density_probability (kernel_signal s.shape _) s.nonneg
    ((kernel_mass s.shape).trans s.norm)
  symm := reflect_plus (kernel_signal s.shape _).good.meas (kernel_even n)
  band := plus_ae (kernel_signal s.shape _).good.meas (kernel_off s.shape 0)
  H := Borel.plus (kernel n 4)
  dom := density_order (kernel_signal s.shape 0) s.upper

theorem density : Law.Density s.filter (kernel n 0) :=
  ⟨kernel_signal s.shape _,kernel_even n,fun _ h ↦ positive_action
    (kernel_signal s.shape _) s.nonneg h⟩

end Valid

end Filtration

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Filtration.density_order
#check @Filtration.Valid.nonneg
#check @Filtration.Valid.filter
#check @Filtration.Valid.density
#print axioms Filtration.density_order
#print axioms Filtration.Valid.nonneg
#print axioms Filtration.Valid.filter
#print axioms Filtration.Valid.density
