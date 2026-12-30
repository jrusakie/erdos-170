module

public import Ruler170.Windows

/-!
# Condensation of the actual measure

All identities are between positive measures. The two correction terms that
would carry a minus sign in the signed version are moved to the other side.
No disintegration or density assumption on either cluster is involved.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
open scoped ENNReal NNReal
noncomputable section

namespace Ruler170.Split
open Windows SparseRulers Reduction Ruler170.Dual

def tailLaw (μ : Measure ℝ) : Measure ℝ :=
  (1 / initial μ).toNNReal • cross μ
def bulk (μ : Measure ℝ) : Measure ℝ :=
  (initial μ).toNNReal • dirac 0 + tailLaw μ

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

instance : IsFiniteMeasure (tailLaw μ) := by unfold tailLaw; infer_instance
instance : IsFiniteMeasure (bulk μ) := by unfold bulk; infer_instance

omit [IsFiniteMeasure μ] in
theorem split (hf : μ (Icc (0:ℝ) 1)ᶜ = 0) : front μ + back μ = μ := by
  have dj : Disjoint (Ico (0:ℝ) (1/20)) (Icc (1/20) 1) :=
    disjoint_left.mpr fun _ l r ↦ l.2.not_ge r.1
  rw [front,back, ← restrict_union dj measurableSet_Icc,
    Ico_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  exact restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hf)

theorem support_cross (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ᵐ t ∂cross μ, t ∈ Ioc (0:ℝ) 1 := by
  apply (ae_map_iff (by fun_prop) measurableSet_Ioc).mpr
  filter_upwards [Windows.support μ] with x hx
  exact ⟨sub_pos.mpr (hx.1.2.trans_le hx.2.1),(sub_le_self _ hx.1.1).trans hx.2.2⟩

theorem support_tail (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ᵐ t ∂tailLaw μ, t ∈ Ioc (0:ℝ) 1 := ae_smul_measure (support_cross μ) ((1 / initial μ).toNNReal)

theorem total (hf : μ (Icc (0:ℝ) 1)ᶜ = 0) :
    initial μ + (back μ).real univ = μ.real (Icc 0 1) := by
  have e := congrArg (fun m : Measure ℝ ↦ m.real univ) (split hf)
  rw [measureReal_add_apply, front_mass] at e
  have h : μ.restrict (Icc 0 1) = μ := restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hf)
  exact e.trans (by simpa only [h] using (measureReal_restrict_apply_univ (μ := μ) (Icc 0 1)))

theorem mass_cross (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (cross μ).real univ = initial μ*(back μ).real univ := by
  rw [cross,measureReal_def,map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,
    ← univ_prod_univ,← measureReal_def,measureReal_prod_prod]
  rw [← front_mass]
  rfl

theorem mass (hf : Feasible μ) (ha : 0 < initial μ) :
    (bulk μ).real univ = μ.real (Icc 0 1) := by
  rw [bulk,measureReal_add_apply,measureReal_nnreal_smul_apply,Real.coe_toNNReal _ ha.le,
    tailLaw,measureReal_nnreal_smul_apply,Real.coe_toNNReal _ (by positivity),mass_cross,
    ← total hf.1,probReal_univ,mul_one]
  field_simp

theorem cross_formula (μ : Measure ℝ) [IsFiniteMeasure μ] :
    cross μ = back μ ∗ (front μ).map Neg.neg := by
  have e : (fun z : ℝ × ℝ ↦ z.2-z.1) = (fun z : ℝ × ℝ ↦ z.1-z.2) ∘ Prod.swap := rfl
  have id : (fun z : ℝ × ℝ ↦ z.1-z.2) =
      (fun z : ℝ × ℝ ↦ z.1+z.2) ∘ Prod.map (id : ℝ → ℝ) Neg.neg := by
    funext z
    exact sub_eq_add_neg _ _
  rw [cross,e,← map_map (by fun_prop) measurable_swap,prod_swap,id,
    ← map_map (by fun_prop) (by fun_prop),← map_prod_map _ _ measurable_id measurable_neg,
    Measure.map_id]
  rfl

theorem reverse_formula (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (cross μ).map Neg.neg = front μ ∗ (back μ).map Neg.neg := by
  have e : (Neg.neg : ℝ → ℝ) ∘ (fun z : ℝ × ℝ ↦ z.2-z.1) =
      (fun z : ℝ × ℝ ↦ z.1+z.2) ∘ Prod.map (id : ℝ → ℝ) Neg.neg := by
    funext z
    simp [sub_eq_add_neg]
  rw [cross,map_map measurable_neg (by fun_prop),e,
    ← map_map (by fun_prop) (by fun_prop),← map_prod_map _ _ measurable_id measurable_neg,
    Measure.map_id]
  rfl

def mixed (μ : Measure ℝ) := cross μ + (cross μ).map Neg.neg

instance : IsFiniteMeasure (mixed μ) := by unfold mixed; infer_instance

theorem expand (hf : μ (Icc (0:ℝ) 1)ᶜ = 0) :
    correlation μ = correlation (front μ) + mixed μ + correlation (back μ) := by
  have e := congrArg correlation (split hf)
  rw [← e,correlation_eq,Measure.map_add _ _ measurable_neg,add_conv,conv_add,conv_add,
    mixed,reverse_formula,cross_formula,correlation_eq,correlation_eq]
  change ((front μ ∗ (front μ).map Neg.neg + front μ ∗ (back μ).map Neg.neg) +
    (back μ ∗ (front μ).map Neg.neg + back μ ∗ (back μ).map Neg.neg)) = _
  rw [show (fun x : ℝ ↦ -x) = Neg.neg from rfl]
  ac_rfl

theorem swap (μ : Measure ℝ) [IsFiniteMeasure μ] :
    correlation (cross μ) = correlation (front μ) ∗ correlation (back μ) := by
  rw [correlation_eq,reverse_formula,cross_formula,correlation_eq,correlation_eq]
  have e (u v w z : Measure ℝ) [IsFiniteMeasure u] [IsFiniteMeasure v]
      [IsFiniteMeasure w] [IsFiniteMeasure z] :
      (u ∗ v) ∗ (w ∗ z) = (w ∗ v) ∗ (u ∗ z) := by
    rw [← conv_assoc,← conv_assoc,conv_comm (u ∗ v) w, conv_comm (w ∗ v) u,
        ← conv_assoc,← conv_assoc,conv_comm u w]
  exact e _ _ _ _

private theorem scale (x : ℝ≥0) (ν ξ : Measure ℝ) [IsFiniteMeasure ξ] :
    (x • ν) ∗ ξ = x • (ν ∗ ξ) :=
  Measure.conv_smul_left ν ξ (x : ℝ≥0∞)

theorem swap_normalized (ha : 0 < initial μ) :
    correlation (tailLaw μ) = kernel μ ∗ correlation (back μ) := by
  have xs : (1 / initial μ).toNNReal * (1 / initial μ).toNNReal =
      (1 / (initial μ)^2).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul,Real.coe_toNNReal _ (by positivity),Real.coe_toNNReal _ (by positivity)]
    ring
  rw [correlation_eq,tailLaw,Measure.map_smul _ measurable_neg.aemeasurable,scale,conv_comm,
    scale,smul_smul,xs,conv_comm,← correlation_eq,swap,kernel,scale]
  rfl

omit [IsFiniteMeasure μ] in
theorem raw (ha : 0 < initial μ) :
    (initial μ).toNNReal • tailLaw μ = cross μ := by
  have e : (initial μ).toNNReal * (1/initial μ).toNNReal = 1 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul,Real.coe_toNNReal _ ha.le,Real.coe_toNNReal _ (by positivity),
      NNReal.coe_one,mul_div_cancel₀ _ ha.ne']
  rw [tailLaw,smul_smul,e,one_smul]

theorem formula (hf : Feasible μ) (ha : 0 < initial μ) :
    correlation (bulk μ) + kernel μ ∗ (correlation (front μ) + mixed μ) =
    (initial μ).toNNReal^2 • dirac (0:ℝ) + mixed μ + kernel μ ∗ correlation μ := by
  have r := congrArg (fun m : Measure ℝ ↦ m.map Neg.neg) (raw ha)
  rw [Measure.map_smul _ measurable_neg.aemeasurable] at r
  have e : (dirac (0:ℝ)).map Neg.neg = dirac 0 := by simp
  rw [bulk,correlation_eq,Measure.map_add _ _ measurable_neg,
    Measure.map_smul _ measurable_neg.aemeasurable,e,add_conv,conv_add,conv_add,
    scale,dirac_zero_conv,scale,dirac_zero_conv,conv_comm (tailLaw μ) (_ • _),
    scale,dirac_zero_conv,smul_smul,raw ha,r,← correlation_eq,swap_normalized ha,expand hf.1,
    conv_add _ (correlation (front μ) + mixed μ)]
  unfold mixed
  rw [pow_two]
  ac_rfl

end Ruler170.Split
#print axioms Ruler170.Split.mass
#print axioms Ruler170.Split.formula
