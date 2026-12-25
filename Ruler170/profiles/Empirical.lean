module

public import Profiles.Net
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
# Empirical measures with the physical span in both denominators
-/
@[expose] public section
open Filter MeasureTheory
open scoped Topology NNReal
namespace SparseRulers.Profiles

noncomputable def empirical (N : ℕ) (A : Finset ℕ) : FiniteMeasure ℝ :=
  ⟨(Real.toNNReal (1/Real.sqrt N)) •
    (∑ x ∈ A, Measure.dirac ((x:ℝ)/N)), by infer_instance⟩

theorem empirical_apply (N : ℕ) (A : Finset ℕ) (f : ℝ → ℝ) :
    (∫ x, f x ∂(empirical N A : Measure ℝ)) =
      (∑ i ∈ A, f ((i:ℝ)/N))/Real.sqrt N := by
  change (∫ x, f x ∂((Real.toNNReal (1/Real.sqrt N)) •
    (∑ i ∈ A, Measure.dirac ((i:ℝ)/N)))) = _
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (by positivity), integral_finsetSum_measure]
  · simp only [integral_dirac]
    ring
  · intro i hi
    exact integrable_dirac (by simp)

theorem empirical_mass (N : ℕ) (A : Finset ℕ) :
    ((empirical N A).mass:ℝ) = A.card/Real.sqrt N := by
  have hh := empirical_apply N A (fun _ ↦ 1)
  rw [integral_const,smul_eq_mul,mul_one,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
  simpa only [FiniteMeasure.mass, FiniteMeasure.coeFn_def, Measure.real,
    ENNReal.coe_toNNReal_eq_toReal] using hh

private noncomputable def factor (N : ℕ) : ℝ := Real.sqrt (1+1/(N:ℝ))

private theorem factor_limit : Tendsto factor atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).add
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hh := h.sqrt
  rw [add_zero,Real.sqrt_one] at hh
  exact hh

private theorem scale_test {N : ℕ} (hN : 0 < N) (A : Finset ℕ) (f : Test) :
    factor N * eval N A f = ∫ x, f.fn x ∂(empirical N A : Measure ℝ) := by
  have h : (0:ℝ) < N := by exact_mod_cast hN
  rw [empirical_apply,eval,factor,show (1:ℝ)+1/N=((N:ℝ)+1)/N by field_simp,
    Real.sqrt_div (by positivity)]
  have hs : 0 < Real.sqrt ((N:ℝ)+1) := by positivity
  field_simp

private theorem affine (g : BoundedContinuousFunction ℝ ℝ) :
    ∃ (f : Test) (C : ℝ), ∀ μ : FiniteMeasure ℝ,
      (∫ x, g x ∂(μ : Measure ℝ)) =
        2*C*(∫ x, f.fn x ∂(μ : Measure ℝ)) - C*(∫ x, one.fn x ∂(μ : Measure ℝ)) := by
  let C := ‖g‖ + 1
  have hp : 0 < C := by unfold C; positivity
  let f : Test := {
    fn := fun x ↦ (g x + C) / (2*C)
    cont := (g.continuous.add continuous_const).div_const _
    bounds := by
      intro x
      have hh := g.norm_coe_le_norm x
      rw [Real.norm_eq_abs] at hh
      obtain ⟨hl,hu⟩ := abs_le.mp hh
      exact ⟨div_nonneg (by dsimp [C];linarith) (by positivity),
        (div_le_one (by positivity)).mpr (by dsimp [C];linarith)⟩ }
  refine ⟨f,C,fun μ ↦ ?_⟩
  have hfun : (fun x ↦ g x) = fun x ↦ 2*C*f.fn x - C*one.fn x := by
    funext x
    dsimp [f,one]
    field_simp
    ring
  rw [hfun,integral_sub ((f.integrable _).const_mul _) ((one.integrable _).const_mul _),
      integral_const_mul, integral_const_mul]

theorem weak_net (μ : FiniteMeasure ℝ) (hμ : Feasible (μ : Measure ℝ)) :
    ∃ (N : ChoiceIndex → ℕ) (A : ChoiceIndex → Finset ℕ), Tendsto N atTop atTop ∧
      (∀ i, 0 < N i ∧ IsRuler (N i) (A i)) ∧
      Tendsto (fun i ↦ empirical (N i) (A i)) atTop (𝓝 μ) := by
  obtain ⟨N,A,hN,hA,hnet⟩ := test_net μ hμ
  have tests (f : Test) :
      Tendsto (fun i ↦ ∫ x, f.fn x ∂(empirical (N i) (A i) : Measure ℝ)) atTop
        (𝓝 (∫ x, f.fn x ∂(μ : Measure ℝ))) := by
    have hh := (factor_limit.comp hN).mul (hnet f)
    rw [one_mul] at hh
    exact hh.congr fun i ↦ scale_test (hA i).1 (A i) f
  refine ⟨N,A,hN,hA,FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr (fun g ↦ ?_)⟩
  obtain ⟨f,C,hg⟩ := affine g
  simp_rw [hg]
  exact ((tests f).const_mul (2*C)).sub ((tests one).const_mul C)

end SparseRulers.Profiles
#print axioms SparseRulers.Profiles.weak_net
