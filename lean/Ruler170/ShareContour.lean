module

public import Ruler170.ShareSupport

/-!
# The two parts of the coefficient at a given point

These functions have compact support even when the unsmoothed test
has a nonzero constant tail.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem restricted (h : Continuous f) : Signal ((Icc a b).indicator f) := by
  obtain ⟨C,c⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image h.abs.continuousOn
  refine ⟨⟨h.measurable.indicator measurableSet_Icc,|C|,fun t ↦ ?_⟩,
    h.integrableOn_Icc.integrable_indicator measurableSet_Icc⟩
  by_cases z : t ∈ Icc a b
  · rw [indicator_of_mem z]
    exact (c (mem_image_of_mem _ z)).trans (le_abs_self _)
  rw [indicator_of_notMem z,abs_zero]
  exact abs_nonneg _

theorem times (u : Signal f) (v : Good g) : Signal (fun x ↦ f x * g x) := by
  obtain ⟨C,c⟩ := u.good.bdd
  obtain ⟨D,d⟩ := v.bdd
  refine ⟨⟨u.good.meas.mul v.meas,C*D,fun t ↦ ?_⟩,Borel.product u.first ⟨g,v⟩⟩
  rw [abs_mul]
  exact mul_le_mul (c t) (d t) (abs_nonneg _) ((abs_nonneg _).trans (c 0))

namespace Profiles
variable {k : Tilt} (p : Profiles k) (s : Setting)

def low (f : Test) : Signals := fun i t ↦
  (interval s p.width).indicator (fun z ↦ (√(Borel.weight s.b z))⁻¹) t * (p.N i).apply f.val t

def high (g : Test) : Signals := fun i t ↦
  (interval s p.width).indicator (fun z ↦ √(Borel.weight s.b z)) t * (p.N i).apply g.val t

def contour (f g : Test) : Signals := p.low s f + p.high s g

theorem low_valid (f : Test) : Valid (p.low s f) := by
  have E : Continuous fun z ↦ √(Borel.weight s.b z) := by unfold Borel.weight; fun_prop
  exact fun i ↦ times (restricted (E.inv₀ (fun t ↦ (sqrt_pos_of_pos (weight_pos _ t)).ne')))
    (filtered (p.N i) (good f))

theorem high_valid (g : Test) : Valid (p.high s g) := by
  have E : Continuous fun z ↦ √(Borel.weight s.b z) := by unfold Borel.weight; fun_prop
  exact fun i ↦ times (restricted E) (filtered (p.N i) (good g))

theorem valid (f g : Test) : Valid (p.contour s f g) :=
  fun i ↦ plus (p.low_valid s f i) (p.high_valid s g i)

end Profiles
end Ruler170.Shares
#print axioms Ruler170.Shares.Profiles.valid
