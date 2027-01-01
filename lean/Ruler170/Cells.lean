module

public import Ruler170.Rows

/-!
# Cell averages and the finite-rank model

A test on a finite matrix gives a pointwise inverse bound on bounded
measurable functions. The cells may include or exclude their endpoints
as long as they really partition the closed interval.
-/

@[expose] public section
open Matrix MeasureTheory Set
noncomputable section

namespace Ruler170.Stationary

structure Cells (s l : ℝ) (ι : Type) where
  part : ι → Set ℝ
  index : ℝ → ι
  length : 0 < l
  bSet : ∀ i, MeasurableSet (part i)
  member : ∀ i t, t ∈ part i ↔ t ∈ Icc s 1 ∧ index t = i
  width : ∀ i, volume.real (part i) = l

namespace Cells

variable {s l a w Q : ℝ} {ι : Type} (P : Cells s l ι)

theorem sub (i : ι) : P.part i ⊆ Icc s 1 := fun t h ↦ ((P.member _ t).mp h).1

theorem finite (i : ι) : volume (P.part i) < ⊤ :=
  (measure_mono (P.sub i)).trans_lt isCompact_Icc.measure_lt_top

def avg (f : ℝ → ℝ) (i : ι) : ℝ := (∫ t in P.part i, f t) / l

theorem bounded {f : ℝ → ℝ} {C : ℝ} (h : ∀ t ∈ Icc s 1, |f t| ≤ C) (i : ι) :
    |P.avg f i| ≤ C := by
  have B (t : ℝ) (ht : t ∈ P.part i) : ‖f t‖ ≤ C := by
    rw [Real.norm_eq_abs]
    exact h _ (P.sub i ht)
  rw [avg,abs_div,abs_of_pos P.length,div_le_iff₀ P.length,← Real.norm_eq_abs]
  exact (norm_setIntegral_le_of_norm_le_const (P.finite i) B).trans_eq (by rw [P.width])

theorem diff {f g : ℝ → ℝ} (hf : Piece s f) (hg : Piece s g) :
    P.avg (f-g) = P.avg f - P.avg g := by
  ext i
  simp only [avg,Pi.sub_apply]
  rw [integral_sub hf.integrable.integrableOn hg.integrable.integrableOn,sub_div]

theorem affine {f g : ℝ → ℝ} (hf : Piece s f) (v : ι → ℝ)
    (h : ∀ t ∈ Icc s 1, g t = a*f t + v (P.index t)) (i : ι) :
    P.avg g i = a * P.avg f i + v i := by
  have e : (∫ t in P.part i, g t) = ∫ t in P.part i, a * f t + v i := by
    apply setIntegral_congr_fun (P.bSet i)
    intro t ht
    obtain ⟨hu,hi⟩ := (P.member i t).mp ht
    rw [h t hu,hi]
  unfold avg
  rw [e,integral_add (hf.integrable.integrableOn.const_mul a)
    (integrableOn_const (P.finite i).ne),integral_const_mul,
    setIntegral_const,P.width,smul_eq_mul]
  have hl := P.length.ne'
  field_simp

variable [Fintype ι]

def step (v : ι → ℝ) (t : ℝ) : ℝ := ∑ i, (P.part i).indicator (fun _ ↦ v i) t

theorem on_step (v : ι → ℝ) {t : ℝ} (ht : t ∈ Icc s 1) :
    P.step v t = v (P.index t) := by
  classical
  unfold step
  rw [Finset.sum_eq_single (P.index t)]
  · exact indicator_of_mem ((P.member _ t).mpr ⟨ht,rfl⟩) _
  · intro j _ hj
    exact indicator_of_notMem (fun hu ↦ hj ((P.member _ _).mp hu).2.symm) _
  · simp

theorem off_step (v : ι → ℝ) (t : ℝ) (ht : t ∉ Icc s 1) : P.step v t = 0 :=
  Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (fun h ↦ ht (P.sub i h)) _

theorem bStep (v : ι → ℝ) : Piece s (P.step v) := by
  refine ⟨Finset.measurable_fun_sum _ (fun i _ ↦ measurable_const.indicator (P.bSet i)),
    ⟨‖v‖,fun t ↦ ?_⟩,P.off_step v⟩
  by_cases ht : t ∈ Icc s 1
  · rw [P.on_step v ht,← Real.norm_eq_abs]
    exact norm_le_pi_norm _ _
  · rw [P.off_step v _ ht,abs_zero]
    exact norm_nonneg _

def model (a : ℝ) (M : Matrix ι ι ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  a*f t + P.step (M *ᵥ P.avg f) t

theorem at_point {M : Matrix ι ι ℝ} {f : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc s 1) :
    P.model a M f t = a*f t + (M *ᵥ P.avg f) (P.index t) := by
  rw [model,P.on_step _ ht]

theorem regular (M : Matrix ι ι ℝ) : Regular s (P.model a M) where
  meas f hf := (measurable_const.mul hf.meas).add (P.bStep _).meas
  sub f g hf hg t ht := by
    rw [P.at_point ht,P.at_point ht,P.at_point ht,P.diff hf hg,mulVec_sub]
    simp only [Pi.sub_apply]
    ring

variable [DecidableEq ι] {M : Matrix ι ι ℝ}

theorem resolvent (test : Rows a w Q M) : Resolvent s (P.model a M) Q := by
  have ha : 0 < a := by linarith only [test.alpha]
  have hn := ha.ne'
  constructor
  · intro F hF bounded
    obtain ⟨K,hK⟩ := bounded
    let u := (Icc s 1).indicator F
    have hu : Piece s u := by
      refine ⟨hF.indicator measurableSet_Icc,⟨|K|,fun t ↦ ?_⟩,fun _ h ↦
        indicator_of_notMem h _⟩
      by_cases h : t ∈ Icc s 1
      · rw [show u t = F t from indicator_of_mem h _]
        exact (hK t h).trans (le_abs_self _)
      · rw [show u t = 0 from indicator_of_notMem h _,abs_zero]
        exact abs_nonneg _
    obtain ⟨x,hx⟩ := test.solve (P.avg u)
    let v := M *ᵥ x
    let f := a⁻¹ • (u - P.step v)
    have hf : Piece s f := (hu.sub (P.bStep v)).smul _
    have eq (t : ℝ) (ht : t ∈ Icc s 1) : u t = a*f t + v (P.index t) := by
      simp only [f,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,P.on_step v ht]
      field_simp
      ring
    have e : P.avg f = x := by
      ext i
      have h := congrFun hx i
      rw [shifted_value,P.affine hf v eq i] at h
      exact mul_left_cancel₀ hn (add_right_cancel h.symm)
    refine ⟨f,hf,fun t ht ↦ ?_⟩
    rw [P.at_point ht,e,← eq t ht]
    exact indicator_of_mem ht _
  · intro f hf E he bound
    have h (i : ι) : |(shifted a M *ᵥ P.avg f) i| ≤ E := by
      rw [shifted_value,← P.affine hf (M *ᵥ P.avg f)
        (fun _ ht ↦ P.at_point (M := M) (a := a) (f := f) ht)]
      exact P.bounded bound i
    have bx := test.bound _ E he h
    intro t
    by_cases ht : t ∈ Icc s 1
    · have hM := test.weighted _ E he h (P.index t)
      have b := bound _ ht
      rw [P.at_point ht] at b
      apply le_of_mul_le_mul_left _ ha
      rw [← abs_of_pos ha,← abs_mul,abs_of_pos ha]
      apply le_trans _ (show E + (w*E + 0.000001*‖P.avg f‖) ≤ a*(Q*E) by
        linarith only [mul_le_mul_of_nonneg_right test.cost he,bx])
      exact abs_le.mpr ⟨by linarith only [(abs_le.mp b).1,(abs_le.mp hM).2],
        by linarith only [(abs_le.mp b).2,(abs_le.mp hM).1]⟩
    · rw [hf.off t ht,abs_zero]
      exact mul_nonneg test.pos he

end Cells
end Ruler170.Stationary
#print axioms Ruler170.Stationary.Cells.resolvent
