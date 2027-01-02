module

public import Ruler170.Cells

/-!
# Comparing a kernel with the matrix of cell averages

The estimate charges a separate error for using a reference length in
the matrix when the endpoint of the integration interval moves.
-/

@[expose] public section
open Matrix MeasureTheory Set
noncomputable section

namespace Ruler170.Stationary.Cells

variable {ι : Type} [Fintype ι] {s l : ℝ} (P : Cells s l ι)

theorem split (f : ℝ → ℝ) (hf : Integrable f) (off : ∀ t, t ∉ Icc s 1 → f t = 0) :
    (∫ t, f t) = ∑ i, ∫ t in P.part i, f t := by
  classical
  have E (t : ℝ) : f t = ∑ i, (P.part i).indicator f t := by
    by_cases ht : t ∈ Icc s 1
    · rw [Finset.sum_eq_single (P.index t)]
      · exact (indicator_of_mem ((P.member _ t).mpr ⟨ht,rfl⟩) _).symm
      · intro j _ hj
        exact indicator_of_notMem (fun hu ↦ hj ((P.member _ _).mp hu).2.symm) _
      · simp
    · rw [off t ht]
      exact (Finset.sum_eq_zero fun i _ ↦
        indicator_of_notMem (fun h ↦ ht (P.sub i h)) _).symm
  calc
    _ = ∫ t, ∑ i, (P.part i).indicator f t := by
      exact integral_congr_ae (Filter.Eventually.of_forall E)
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ ↦ hf.indicator (P.bSet i))]
      exact Finset.sum_congr rfl fun i _ ↦ integral_indicator (P.bSet i)

omit [Fintype ι] in
theorem one {f K : ℝ → ℝ} {r : ℝ} (hf : Piece s f)
    (hK : Integrable (fun y ↦ f y*K y)) (hr : 0 ≤ r) (h : ∀ t, |f t| ≤ r)
    (j : ι) (m c e : ℝ) (hh : ∀ y ∈ P.part j, |K y-c| ≤ e) :
    |(∫ y in P.part j, f y * K y) - m * P.avg f j| ≤ (l*e + |m-l*c|)*r := by
  have U (y : ℝ) (hy : y ∈ P.part j) : ‖f y * K y - f y*c‖ ≤ r*e := by
    rw [← mul_sub,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (h _) (hh y hy) (abs_nonneg _) hr
  have J := norm_setIntegral_le_of_norm_le_const (P.finite j) U
  rw [P.width, Real.norm_eq_abs,
    integral_sub (hK.integrableOn) ((hf.integrable.integrableOn).mul_const c),
    integral_mul_const] at J
  have H := mul_le_mul_of_nonneg_left (P.bounded (fun t _ ↦ h t) j) (abs_nonneg (m-l*c))
  rw [← abs_mul] at H
  have e1 : (∫ y in P.part j, f y)*c = l*c*P.avg f j := by
    have ne := P.length.ne'
    unfold avg
    field_simp
  rw [e1] at J
  rw [show (∫ y in P.part j, f y * K y) - m * P.avg f j =
    ((∫ y in P.part j, f y * K y) - l*c*P.avg f j) - (m-l*c)*P.avg f j by ring]
  exact (abs_sub _ _).trans ((add_le_add J H).trans_eq (by ring))

theorem quadrature {f K : ℝ → ℝ} {r : ℝ} (hf : Piece s f)
    (hK : Integrable (fun y ↦ f y*K y)) (hr : 0 ≤ r) (h : ∀ t, |f t| ≤ r)
    (M : Matrix ι ι ℝ) (i : ι) (c e : ι → ℝ)
    (hu : ∀ j, ∀ y ∈ P.part j, |K y - c j| ≤ e j) :
    |(∫ y, f y * K y) - (M *ᵥ P.avg f) i| ≤
      (∑ j, (l*e j + |M i j-l*c j|))*r := by
  rw [P.split _ hK (fun t ht ↦ by simp [hf.off t ht])]
  change |(∑ j, ∫ y in P.part j, f y*K y) - ∑ j, M i j*P.avg f j| ≤ _
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun j _ ↦ P.one hf hK hr h j _ _ _ (hu j)

end Ruler170.Stationary.Cells
#print axioms Ruler170.Stationary.Cells.quadrature
