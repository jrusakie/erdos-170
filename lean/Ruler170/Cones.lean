module

public import Ruler170.Fourier

/-! # The two ends and both cone inequalities, with open lower cutoffs -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Harmonic
open SparseRulers Ruler170.Dual

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a b t u v B : ℝ}

theorem even_open (hf : Feasible μ) (p : 0 ≤ a) :
    (fold μ).real (Ioc a b) = 2*(slack μ).real (Ioc a b) := by
  have E : (fun x : ℝ ↦ |x|) ⁻¹' Ioc a b = Ioc a b ∪ (Neg.neg ⁻¹' Ioc a b) := by
    ext x
    simp only [mem_preimage,mem_union,mem_Ioc]
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
      exact (or_iff_left (by rintro ⟨l,_⟩; linarith)).symm
    rw [abs_of_nonpos h]
    exact (or_iff_right (by rintro ⟨l,_⟩; linarith)).symm
  have D : Disjoint (Ioc a b) (Neg.neg ⁻¹' Ioc a b) := by
    apply disjoint_left.mpr
    intro x h g
    change -x ∈ Ioc a b at g
    linarith [h.1,g.1]
  have F : (slack μ).real (Neg.neg ⁻¹' Ioc a b) = (slack μ).real (Ioc a b) := by
    rw [measureReal_def,← map_apply measurable_neg measurableSet_Ioc,slack_even hf]
    rfl
  rw [fold,measureReal_def,map_apply (by fun_prop) measurableSet_Ioc,E,← measureReal_def,
    measureReal_union D (measurable_neg measurableSet_Ioc),F,two_mul]

theorem lag_measure (hf : Feasible μ) (p : 0 ≤ a) (q : a ≤ b) (r : b ≤ 1) :
    (correlation μ).real (Ioc a b) = b-a+(fold μ).real (Ioc a b)/2 := by
  have S : Ioc a b ⊆ Icc (-1:ℝ) 1 :=
    fun x hx ↦ ⟨by linarith [hx.1],hx.2.trans r⟩
  rw [← balance hf,measureReal_add_apply,measureReal_restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr S,Real.volume_real_Ioc,even_open hf p]
  rw [max_eq_left (sub_nonneg.mpr q)]
  ring

theorem ends (hf : Feasible μ) (p : 0 < t) (q : t ≤ 1) :
    t ≤ μ.real (Ico 0 t)*μ.real (Ioc (1-t) 1) := by
  have lo : t ≤ (correlation μ).real (Ioc (1-t) 1) := by
    rw [lag_measure hf (by linarith) (by linarith) le_rfl]
    linarith only [show 0 ≤ (fold μ).real (Ioc (1-t) 1) from measureReal_nonneg]
  refine lo.trans ?_
  rw [← measureReal_prod_prod,correlation,measureReal_def,map_apply (by fun_prop) measurableSet_Ioc,
    measureReal_def]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  have S : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := mem_ae_iff.mpr hf.1
  filter_upwards [quasiMeasurePreserving_fst.ae S,quasiMeasurePreserving_snd.ae S] with z h g
  intro e
  change z.2 - z.1 ∈ Ioc (1-t) 1 at e
  change z.1 ∈ Icc (0:ℝ) 1 at h
  change z.2 ∈ Icc (0:ℝ) 1 at g
  exact ⟨⟨h.1,by linarith [g.2,e.1]⟩,by linarith [h.1,e.1],g.2⟩

theorem ends_weighted (hf : Feasible μ) (p : 0 < t) (q : t ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    2*√(u*v*t) ≤ u*μ.real (Ico 0 t)+v*μ.real (Ioc (1-t) 1) := by
  have x : 0 ≤ μ.real (Ico 0 t) := measureReal_nonneg
  have y : 0 ≤ μ.real (Ioc (1-t) 1) := measureReal_nonneg
  have r := mul_le_mul_of_nonneg_left (ends hf p q) (mul_nonneg hu hv)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  linarith only [r,sq_nonneg (u*μ.real (Ico 0 t)-v*μ.real (Ioc (1-t) 1))]

private theorem rectangle {L R : Set ℝ} (h : ∀ x ∈ L, ∀ y ∈ R, y-x ∈ Ioc a b) :
    μ.real L*μ.real R ≤ (correlation μ).real (Ioc a b) := by
  rw [← measureReal_prod_prod,correlation,measureReal_def,measureReal_def,
    map_apply (by fun_prop) measurableSet_Ioc]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun z hz ↦ h z.1 hz.1 z.2 hz.2))

private theorem cancel {m n w r χ : ℝ} (p : 0 < t) (a : 0 ≤ m)
    (d : 0 ≤ χ) (e : χ*r ≤ t) (f : t ≤ m*n) (g : w*n ≤ r) : χ*w ≤ m := by
  have i : 0 < n := by
    by_contra! h
    linarith only [p,f,mul_nonpos_of_nonneg_of_nonpos a h]
  apply le_of_mul_le_mul_right _ i
  rw [mul_assoc]
  exact ((mul_le_mul_of_nonneg_left g d).trans e).trans f

theorem cones (hf : Feasible μ) (p : 0 < t) (q : t ≤ 1) (l : 0 ≤ u)
    (m : u < v) (r : t+v ≤ 1) (e : (fold μ).real (Icc (1-t-v) 1) ≤ B)
    {χ : ℝ} (d : 0 ≤ χ) (b : χ*(t+v-u+B/2) ≤ t) :
    χ*μ.real (Icc u v) ≤ μ.real (Ico 0 t) ∧
    χ*μ.real (Icc (1-v) (1-u)) ≤ μ.real (Ioc (1-t) 1) := by
  have h : (correlation μ).real (Ioc (1-t-v) (1-u)) ≤ t+v-u+B/2 := by
    rw [lag_measure hf (by linarith) (by linarith) (by linarith)]
    have s : Ioc (1-t-v) (1-u) ⊆ Icc (1-t-v) 1 :=
      fun x hx ↦ ⟨hx.1.le,by linarith [hx.2]⟩
    linarith only [(measureReal_mono s).trans e]
  have j := ends hf p q
  constructor
  · apply cancel p measureReal_nonneg d b j
    apply le_trans _ h
    apply rectangle
    rintro x ⟨x₀,x₁⟩ y ⟨y₀,y₁⟩
    exact ⟨by linarith,by linarith⟩
  rw [mul_comm] at j
  apply cancel p measureReal_nonneg d b j
  rw [mul_comm]
  apply le_trans _ h
  apply rectangle
  rintro x ⟨x₀,x₁⟩ y ⟨y₀,y₁⟩
  exact ⟨by linarith,by linarith⟩

end Ruler170.Harmonic
#print axioms Ruler170.Harmonic.cones
