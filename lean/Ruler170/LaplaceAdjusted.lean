module

public import Ruler170.LaplaceTransport
public import Ruler170.SplineShift

/-! La separación del cuarto factor persiste en el parámetro ajustado. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Harmonic.Laplace
open SparseRulers Ruler170.Branches.Trees.RootArc

open Ruler170.Branches
namespace Extra
variable {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) (hL : LeftMass μ)

include hf hc hL

theorem transport4x : ‖P μ (point b4) - P μ (point b4x)‖ ≤ 0.024 := by
  have g : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := mem_ae_iff.mpr hf.1
  have i (s : ℂ) : Integrable (damp s) μ := on_segment g (by unfold damp; fun_prop)
  have f : Integrable frontSaving μ := (integrable_const _).indicator measurableSet_Ico
  change ‖(∫ x, damp (point b4) x ∂μ) - (∫ x, damp (point b4x) x ∂μ)‖ ≤ _
  rw [← integral_sub (i _) (i _)]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono_ae ((i _).sub (i _)).norm
    (((integrable_const (0.152:ℝ)).sub f).const_mul 0.1211)
    (g.mono fun _ hx ↦ damp4x hx.1)).trans
  simp only [Pi.sub_apply,integral_const_mul]
  rw [integral_sub (integrable_const _) f,integral_const,smul_eq_mul,recenter g]
  simp only [frontSaving,integral_indicator_const _ measurableSet_Ico,smul_eq_mul]
  linarith only [(mass_bounds hf hc).2.1,second_raise hf hc hL]

theorem adjusted_bound {p r : ℝ} (h : p ≤ ‖P μ (point b4)‖)
    (p0 : 0.024 < p) (e : 0.004723 ≤ (p-0.024)*r) :
    ‖Q μ (point b4x)‖ ≤ r := by
  have u : p - 0.024 ≤ ‖P μ (point b4x)‖ := by
    linarith only [h,transport4x hf hc hL,
      norm_le_norm_sub_add (P μ (point b4)) (P μ (point b4x))]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr p0)
  exact (mul_le_mul_of_nonneg_right u (norm_nonneg _)).trans ((adjusted_product hf hc).trans e)

theorem adjusted_all : ‖Q μ (point b4x)‖ ≤ ((442:ℤ):ℝ)/10000 :=
  adjusted_bound hf hc hL (fourth_split hf hc hL).1 (by norm_num) (by norm_num)

theorem adjusted_west {l h : ℕ} (e : Land μ ⟨18,l,h⟩)
    (s : 2200 ≤ l ∧ l ≤ h ∧ h ≤ 3200) :
    ‖Q μ (point b4x)‖ ≤ ((285:ℤ):ℝ)/10000 :=
  adjusted_bound hf hc hL (west4_split hf hc hL (widen e s.2.1 s.1 s.2.2)).1
    (by norm_num) (by norm_num)

theorem adjusted_shift {l h : ℕ} (e : Land μ ⟨18,l,h⟩)
    (s : 2600 ≤ l ∧ l ≤ h ∧ h ≤ 3200) :
    ‖Q μ (point b4x)‖ ≤ ((177:ℤ):ℝ)/10000 :=
  adjusted_bound hf hc hL (shift_split hf hc hL (widen e s.2.1 s.1 s.2.2)).1
    (by norm_num) (by norm_num)

theorem adjusted_bridge {l h : ℕ} (e : Land μ ⟨18,l,h⟩)
    (s : 3200 ≤ l ∧ l ≤ h ∧ h ≤ 3500) :
    ‖Q μ (point b4x)‖ ≤ ((172:ℤ):ℝ)/10000 :=
  adjusted_bound hf hc hL (bridge_split hf hc hL (widen e s.2.1 s.1 s.2.2)).1
    (by norm_num) (by norm_num)

end Extra
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace.Extra
#check @adjusted_all
#check @adjusted_shift
#print axioms transport4x
#print axioms adjusted_all
#print axioms adjusted_west
#print axioms adjusted_shift
#print axioms adjusted_bridge
