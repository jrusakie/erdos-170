module

public import Ruler170.WeightedShift
public import Ruler170.FrequencyProduct
public import Ruler170.ProjectedForm

/-!
# From a kernel test at each variance to the projection comparison

The factorization and the leakage bound are imposed before choosing
the residual. The latter is a scalar bound at each angular frequency.
-/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Borel
open Ruler170.Spectral

structure KernelTests (k : Tilt) (M : Factors) (v : ℝ) : Prop where
  factor : Matches M k.H
  zero : v = 0 → k.H = dirac 0
  cap : ∀ t, 0.556406*(gain M t * deficit v t) ≤ Smoothed.leakage v

variable {k : Tilt} {M : Factors}

theorem KernelTests.amount {v : ℝ} (p : KernelTests k M v) : 0 ≤ Smoothed.leakage v := by
  simpa [deficit,flat,Spectral.base,span,min_eq_left (show 0 ≤ π/2 by positivity)] using p.cap 0

namespace Setting
variable (s : Setting)

def components (M : Factors) := products M s.baseSignal

theorem regular (M : Factors) (i : Fin 2) : Regular (s.components M i) :=
  (s.signal.apply (M i)).regular

theorem leakage_bound (d : Localization.Data s.a s.b s.μ) (l : 0.62660077360 ≤ s.a)
    (k0 : KernelTests k M s.V) (e : ResidualTests s.b s.h s.p) :
    s.A * loss s.V (distribution (s.components M)) ≤ Smoothed.leakage s.V := by
  apply spectral_loss (s.regular M) s.signal_regular (s.signal_energy d l e) k0.amount
  intro t
  have B : s.A*(gain M (Spectral.scale t)*deficit s.V (Spectral.scale t)) ≤ Smoothed.leakage s.V/0.8827797 := by
    rw [le_div_iff₀ (by norm_num)]
    have u : s.A ≤ 0.630288 := d.high
    have a : 0 ≤ s.A := s.small.le
    linarith only [mul_le_mul_of_nonneg_left (k0.cap (Spectral.scale t)) a,
      mul_le_mul_of_nonneg_right u k0.amount,k0.amount]
  rw [components,s.signal.gain_eq]
  have z : 0 ≤ power s.baseSignal t := sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_right B z]

def Estimates (d : Localization.Data s.a s.b s.μ) (w : Corners s) (k : Tilt)
    (M : Factors) (P : Grid) (x y : ℝ) : Prop :=
  let u := s.tests d k w
  let F := s.components M
  ResidualTests s.b s.h s.p ∧ u.Direct (s.energy k) ∧
  (∀ i, (∫ z, tested (F i) z ∂Split.base s.b) ≤ P.upper (fun x ↦ |F i x|)) ∧
  ∀ a ∈ ({0.6219,0.6303} : Set ℝ), ∀ r ∈ ({-0.0048,0.0071} : Set ℝ),
    (∑ i, P.lower a r (F i)) ≤ u.trialForm (distribution F) a r - u.needed x y

theorem projected (d : Localization.Data s.a s.b s.μ) (l : 0.62660077360 ≤ s.a)
    {w : Corners s} {P : Grid} {x y : ℝ} (k0 : KernelTests k M s.V)
    (E : s.Estimates d w k M P x y) : (s.tests d k w).Projected P x y := by
  obtain ⟨e,main,upper,lower⟩ := E
  refine ⟨⟨distribution (s.components M),s.components M,finite_distribution (s.regular M),?_⟩,main⟩
  exact ⟨s.lag_wave k0.factor _ rfl,canonical (s.regular M) (fun i ↦ (s.signal.apply _).good),
    s.leakage_bound d l k0 e,upper,lower⟩

end Setting
end Ruler170.Borel
#print axioms Ruler170.Borel.Setting.projected
