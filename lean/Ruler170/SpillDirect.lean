module

public import Ruler170.SpillCompact

/-! Integración directa con la masa real del hueco, incluso si es nula. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

/-- La reserva sólo se gasta antes de 0,02. -/
def rebate (C : ℝ) : ℝ → ℝ := (Ioo 0 (0.02:ℝ)).indicator (fun _ ↦ C)

theorem direct {ν : Measure ℝ} [IsFiniteMeasure ν] {a γ P v C g : ℝ}
    (ha : 0 < a) (hm : ν.real univ = a*γ)
    (hp : 0 ≤ P) (hc : 0 ≤ C) (small : ν.real (Ioo 0 0.02) / a ≤ 5.70*v)
    {f : ℝ → ℝ} (hf : Integrable f ν) (hg : (∫ t, f t ∂ν) = a*g)
    (h : ∀ᵐ t ∂ν, 0 ≤ P + γ*(f t + rebate C t)) : -5.70*C*v ≤ g+P := by
  have E := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp small) hc
  by_cases hn : ν = 0
  · rw [hn,integral_zero_measure] at hg
    rw [hn,measureReal_def] at E
    simp only [FunLike.coe_zero,Pi.zero_apply,ENNReal.toReal_zero,zero_mul] at E
    apply le_of_mul_le_mul_left _ ha
    linarith only [E,hg,mul_nonneg ha.le hp]
  let : NeZero ν := ⟨hn⟩
  have pos : 0 < a*γ := hm ▸ (measureReal_univ_pos (μ := ν))
  have hr : Integrable (rebate C) ν := (integrable_const C).indicator measurableSet_Ioo
  have M := integral_nonneg_of_ae h
  have R : (∫ t, rebate C t ∂ν) = ν.real (Ioo 0 0.02) * C :=
    integral_indicator_const C measurableSet_Ioo
  have T : Integrable (fun x ↦ f x + rebate C x) ν := hf.add hr
  rw [integral_add (integrable_const P) (T.const_mul γ),
    integral_const,smul_eq_mul,hm,integral_const_mul,integral_add hf hr,hg,R] at M
  apply le_of_mul_le_mul_left _ pos
  linarith only [M,mul_le_mul_of_nonneg_left E (pos_of_mul_pos_right pos ha.le).le]

theorem direct_point (A : Axes) {F L : Signals} (hF : Valid F) (hL : Valid L)
    {γ n C z : ℝ} (hγ : 0 ≤ γ) (payment : γ*Shares.gap.price A L ≤ n+C)
    (expansion : n + pairing F L ≤ z) :
    0 ≤ Shares.gap.joint A F + γ*(z+C) := by
  linarith only [Shares.gap.sum A hF hL γ,mul_le_mul_of_nonneg_left payment hγ,
    mul_le_mul_of_nonneg_left expansion hγ]

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @direct
#check @direct_point
#print axioms direct
#print axioms direct_point
