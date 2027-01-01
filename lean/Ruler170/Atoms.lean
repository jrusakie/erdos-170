module

public import Ruler170.Cubature
public import Ruler170.Tests

/-! # Compressing bounded Borel probes to a positive atomic measure -/

@[expose] public section
open MeasureTheory Measure Filter Set
open scoped NNReal
noncomputable section

namespace Ruler170.Quadrature
open Ruler170.Borel

def Small (n : ℕ) (μ : Measure ℝ) :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → ℝ) (w : ι → ℝ≥0),
    Fintype.card ι ≤ n ∧ (∀ i, x i ∈ Icc 0 1) ∧ μ = ∑ i, w i • dirac (x i)

theorem Small.carries {n : ℕ} {μ : Measure ℝ} (h : Small n μ) :
    ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1 := by
  obtain ⟨ι,i,x,w,_,m,rfl⟩ := h
  rw [ae_finsetSum_measure_iff]
  intro j _
  exact ae_smul_measure (by simpa using m j) _

theorem atoms {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1)
    (F : Finset Test) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ Small (F.card+1) ν ∧ μ.real univ = ν.real univ ∧
      ∀ f ∈ F, (∫ x, f.val x ∂μ) = ∫ x, f.val x ∂ν := by
  by_cases z : μ univ = 0
  · have Z : μ = 0 := measure_univ_eq_zero.mp z
    refine ⟨μ,inferInstance,⟨Empty,inferInstance,Empty.elim,Empty.elim,by simp,
      fun i ↦ i.elim,by simp [Z]⟩,rfl,fun _ _ ↦ rfl⟩
  let f := fun t (i : ↥F) ↦ i.val.val t
  obtain ⟨κ,i,x,w,c,X,W,m,E⟩ :=
    finite h z f (fun j ↦ (good j.val).meas) (fun j ↦ (good j.val).integrable _)
  let a := fun k ↦ (w k).toNNReal
  let ν := ∑ k, a k • dirac (x k)
  have J (v : ℝ → ℝ) (V : Good v) : (∫ t, v t ∂ν) = ∑ k, w k * v (x k) := by
    unfold ν
    rw [integral_finsetSum_measure (fun _ _ ↦ V.integrable _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_smul_nnreal_measure,integral_dirac,NNReal.smul_def,smul_eq_mul]
    exact congrArg (· * v (x k)) (Real.coe_toNNReal _ (W k).le)
  refine ⟨ν,by unfold ν; infer_instance,⟨κ,i,x,a,by simpa using c,X,rfl⟩,?_,?_⟩
  · simpa only [integral_const,smul_eq_mul,mul_one,m] using (J _ (Good.const 1)).symm
  intro u hu
  rw [J _ (good u)]
  exact (E ⟨u,hu⟩).symm

end Ruler170.Quadrature
#print axioms Ruler170.Quadrature.atoms
