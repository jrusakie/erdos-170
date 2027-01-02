module

public import Ruler170.Reduction
public import Ruler170.Identity
public import Ruler170.Translation
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.SubFinite

/-!
# The dual inequality at the level of measures

The excess is scaled by the initial mass. The subtraction defining it is the
positive part in the lattice of measures, including all singular mass.
In the proof, both copies of the excess fit in the slack, even when the slack
has an atom at zero. No continuity of the test function is used.
-/

@[expose] public section
noncomputable section
open MeasureTheory Measure Filter Set
open scoped ENNReal

namespace Ruler170.Dual
open SparseRulers Reduction

def correlation (μ : Measure ℝ) :=
  (μ.prod μ).map (fun z : ℝ × ℝ => z.2 - z.1)

def cross (μ : Measure ℝ) :=
  ((μ.restrict (Ico 0 (1/20))).prod (μ.restrict (Icc (1/20) 1))).map
    (fun z : ℝ × ℝ => z.2 - z.1)

def slack (μ : Measure ℝ) := correlation μ - volume.restrict (Icc (-1) 1)

def overflow (μ : Measure ℝ) (b : ℝ) :=
  (cross μ).restrict (Icc b 1) - volume.restrict (Icc b 1)

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ} {h : ℝ → ℝ}

instance correlation_finite : IsFiniteMeasure (correlation μ) := by
  unfold correlation
  infer_instance

instance cross_finite : IsFiniteMeasure (cross μ) := by
  unfold cross
  infer_instance

instance slack_finite : IsFiniteMeasure (slack μ) := by
  unfold slack
  infer_instance

instance overflow_finite : IsFiniteMeasure (overflow μ b) := by
  unfold overflow
  infer_instance

theorem correlation_eq (μ : Measure ℝ) [IsFiniteMeasure μ] :
    correlation μ = μ.conv (μ.map (fun x => -x)) := by
  have g : Measurable (fun z : ℝ × ℝ => z.1-z.2) := by fun_prop
  have e : (fun z : ℝ × ℝ => z.2-z.1) = (fun z : ℝ × ℝ => z.1-z.2) ∘ Prod.swap := rfl
  rw [correlation, e, ← map_map g measurable_swap, prod_swap, Endpoint.difference_map]

theorem correlation_even (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (correlation μ).map Neg.neg = correlation μ := by
  have e : (Neg.neg : ℝ → ℝ) ∘ (fun z : ℝ × ℝ => z.2-z.1) =
      fun z => z.1-z.2 := by funext z; simp
  rw [correlation, map_map measurable_neg (by fun_prop), e, Endpoint.difference_map,
    ← correlation_eq]
  rfl

theorem balance (hf : Feasible μ) :
    slack μ + volume.restrict (Icc (-1) 1) = correlation μ := by
  apply Measure.sub_add_cancel_of_le
  rw [correlation_eq]
  exact hf.2

theorem slack_even (hf : Feasible μ) :
    (slack μ).map Neg.neg = slack μ := by
  let L : Measure ℝ := volume.restrict (Icc (-1) 1)
  have he : L.map Neg.neg = L := by
    have e : (Neg.neg : ℝ → ℝ) ⁻¹' Icc (-1) 1 = Icc (-1) 1 := by
      ext t
      simp only [mem_preimage,mem_Icc]
      constructor <;> rintro ⟨l,u⟩ <;> constructor <;> linarith
    have eq := Measure.restrict_map (μ := (volume : Measure ℝ)) measurable_neg
      (measurableSet_Icc (a := (-1:ℝ)) (b := 1))
    rw [e, Measure.map_neg_eq_self] at eq
    exact eq.symm
  have eq := Measure.map_add (slack μ) L measurable_neg
  rw [balance hf, correlation_even, he] at eq
  have lfin : IsFiniteMeasure L := by unfold L; infer_instance
  calc
    _ = (slack μ).map Neg.neg + L - L := Measure.add_sub_cancel.symm
    _ = slack μ := by rw [← eq]; rfl

theorem cross_le (μ : Measure ℝ) [IsFiniteMeasure μ] : cross μ ≤ correlation μ :=
  Measure.map_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
    (by fun_prop)

theorem gap_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (b : ℝ) :
    gap μ b = (cross μ).real (Ioo 0 b) / initial μ := by
  rw [cross, measureReal_def, map_apply (by fun_prop) measurableSet_Ioo]
  rfl

/-- The subtracted baseline is present only once. -/
theorem overflow_le (hf : Feasible μ) (hb : 0 < b) :
    overflow μ b ≤ (slack μ).restrict (Icc b 1) := by
  apply Measure.sub_le_of_le_add
  have sub : Icc b 1 ⊆ Icc (-1) 1 := Icc_subset_Icc (by linarith) le_rfl
  have le := Measure.restrict_mono_measure (s := Icc b 1) (cross_le μ)
  rw [← balance hf, restrict_add, restrict_restrict measurableSet_Icc, inter_eq_left.mpr sub] at le
  exact le

theorem both_sides (hf : Feasible μ) (hb : 0 < b) :
    overflow μ b + (overflow μ b).map Neg.neg ≤ slack μ := by
  have le := overflow_le hf hb
  have neg := Measure.map_mono le measurable_neg
  have e : (Neg.neg : ℝ → ℝ) ⁻¹' Icc (-1) (-b) = Icc b 1 := by
    ext x
    simp only [mem_preimage,mem_Icc]
    constructor <;> rintro ⟨l,u⟩ <;> constructor <;> linarith
  have eq := Measure.restrict_map (μ := slack μ) measurable_neg
    (measurableSet_Icc (a := (-1:ℝ)) (b := -b))
  rw [slack_even hf, e] at eq
  rw [← eq] at neg
  have dis : Disjoint (Icc b 1) (Icc (-1) (-b)) := by
    rw [Set.disjoint_left]
    intro x h₁ h₂
    linarith [h₁.1, h₂.2]
  refine (add_le_add le neg).trans ?_
  rw [← restrict_union dis measurableSet_Icc]
  exact Measure.restrict_le_self

omit [IsFiniteMeasure μ] in
theorem slack_support (hf : Feasible μ) :
    ∀ᵐ t ∂slack μ, t ∈ Icc (-1:ℝ) 1 := by
  apply ae_mono (show slack μ ≤ correlation μ from Measure.sub_le)
  apply ae_map_iff (by fun_prop) (by exact measurableSet_Icc) |>.mpr
  have hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := mem_ae_iff.mpr hf.1
  filter_upwards [quasiMeasurePreserving_fst.ae hs, quasiMeasurePreserving_snd.ae hs] with z h₁ h₂
  change 0 ≤ z.1 ∧ z.1 ≤ 1 at h₁
  change 0 ≤ z.2 ∧ z.2 ≤ 1 at h₂
  exact ⟨by linarith, by linarith⟩

/-- This measure has density a₁u in the notation of the paper. -/
def clipped (μ : Measure ℝ) (b : ℝ) := (cross μ).restrict (Icc b 1) - overflow μ b

instance clipped_finite : IsFiniteMeasure (clipped μ b) := by
  unfold clipped
  infer_instance

theorem clipping (μ : Measure ℝ) [IsFiniteMeasure μ] (b : ℝ) :
    clipped μ b + overflow μ b = (cross μ).restrict (Icc b 1) ∧
    clipped μ b ≤ volume.restrict (Icc b 1) := by
  have le : overflow μ b ≤ (cross μ).restrict (Icc b 1) := Measure.sub_le
  refine ⟨Measure.sub_add_cancel_of_le le, Measure.sub_le_of_le_add ?_⟩
  rw [add_comm]
  exact Measure.sub_le_iff_le_add.mp (le_refl (overflow μ b))

theorem greatest (μ : Measure ℝ) [IsFiniteMeasure μ] (b : ℝ) {ν : Measure ℝ}
    (hc : ν ≤ (cross μ).restrict (Icc b 1)) (hl : ν ≤ volume.restrict (Icc b 1)) :
    ν ≤ clipped μ b := by
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le _ hc
  have hle : overflow μ b ≤ (cross μ).restrict (Icc b 1) - ν :=
    Measure.sub_le_of_le_add <| by
      nth_rw 1 [← Measure.sub_add_cancel_of_le hc]
      exact add_le_add le_rfl hl
  have eq := (clipping μ b).1
  have h' : (cross μ).restrict (Icc b 1) - ν + ν ≤
      clipped μ b + ((cross μ).restrict (Icc b 1) - ν) := by
    rw [Measure.sub_add_cancel_of_le hc]
    exact eq.ge.trans (add_le_add le_rfl hle)
  rw [add_comm] at h'
  have r := Measure.sub_le_of_le_add h'
  rwa [Measure.add_sub_cancel] at r

theorem cross_of_point (pt : ∀ᵐ t ∂μ.restrict (Ico 0 (1/20)), t = (0:ℝ))
    {S : Set ℝ} (hs : MeasurableSet S) (sub : S ⊆ Icc (1/20) 1) :
    (cross μ).real S = initial μ * μ.real S := by
  have he : (fun z : ℝ × ℝ => z.2-z.1) =ᵐ[
      (μ.restrict (Ico 0 (1/20))).prod (μ.restrict (Icc (1/20) 1))] Prod.snd := by
    filter_upwards [quasiMeasurePreserving_fst.ae pt] with z hz
    exact sub_eq_self.mpr hz
  have pre : (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' S = univ ×ˢ S := by ext; simp
  rw [cross, measureReal_def, Measure.map_congr he, map_apply measurable_snd hs, pre,
    prod_prod, restrict_apply MeasurableSet.univ, univ_inter,
    restrict_apply hs, inter_eq_left.mpr sub, ENNReal.toReal_mul]
  rfl

theorem terminal_eq (p : Profile a b h) {S : Set ℝ} (hs : MeasurableSet S) (sub : S ⊆ Icc b 1) :
    (Profile.measure a h).real S = ∫ x in S, h x := by
  have nz : (0:ℝ) ∉ S := fun e => p.start.not_ge (sub e).1
  rw [measureReal_def, Profile.measure, add_apply, smul_apply, dirac_apply,
    indicator_of_notMem nz, smul_zero, zero_add, withDensity_apply _ hs,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ p.nonneg)
       p.measurable.aestronglyMeasurable]
  rfl

/-- The atom at zero, if any, is counted only in the integral on the right. -/
theorem half (hf : Feasible μ) (hb : 0 < b) {g : ℝ → ℝ} (hg : Measurable g)
    (hi : Integrable g (slack μ)) (hn : ∀ t ∈ Icc (-1:ℝ) 1, 0 ≤ g t) (he : ∀ t, g (-t) = g t) :
    (∫ t, g t ∂overflow μ b) ≤ (∫ t, g t ∂slack μ) / 2 := by
  have le := both_sides hf hb
  have i := hi.mono_measure le
  have h := integral_mono_measure le ((slack_support hf).mono hn) hi
  rw [integral_add_measure i.left_of_add_measure i.right_of_add_measure,
      integral_map measurable_neg.aemeasurable hg.aestronglyMeasurable] at h
  simp only [he] at h
  linarith only [h]

/-- On any measurable subset of the unit interval, the square of the integral
is bounded by the global integral of the square. -/
theorem square_integral {S : Set ℝ} (sub : S ⊆ Icc 0 1) {d : ℝ → ℝ}
    (hd : Integrable d) (hd₂ : Integrable (fun x => d x ^ 2)) :
    (∫ x in S, d x)^2 ≤ ∫ x, d x ^ 2 := by
  let A := ∫ x in S, d x
  have fin : volume S ≠ ∞ := ne_top_of_le_ne_top (measure_Icc_lt_top (μ := volume)).ne
    (measure_mono sub)
  have vs : volume.real S ≤ 1 := by
    refine (measureReal_mono sub measure_Icc_lt_top.ne).trans ?_
    rw [Real.volume_real_Icc_of_le zero_le_one]
    norm_num
  have ic : IntegrableOn (fun _ : ℝ => A^2) S volume := integrableOn_const fin
  have cmp : (∫ x in S, 2*A*d x) ≤ ∫ x in S, d x^2 + A^2 := by
    refine integral_mono ((hd.const_mul _).integrableOn) (hd₂.integrableOn.add ic) ?_
    intro x
    change 2*A*d x ≤ d x^2 + A^2
    linarith only [sq_nonneg (d x - A)]
  rw [integral_const_mul, integral_add hd₂.integrableOn ic, setIntegral_const, smul_eq_mul] at cmp
  have e := integral_mono_measure (Measure.restrict_le_self (μ := volume) (s := S))
    (ae_of_all _ (fun x => sq_nonneg (d x))) hd₂
  have w := mul_le_mul_of_nonneg_right vs (sq_nonneg A)
  change 2*A*A ≤ (∫ x in S, d x^2) + volume.real S * A^2 at cmp
  change A^2 ≤ _
  linarith only [cmp, e, w]

/-- At variance zero the norm is unsmoothed. This formulation uses the
first variation p and the residual d only through their ordinary integrals. -/
def Unsmoothed (a b : ℝ) (h : ℝ → ℝ) (μ : Measure ℝ) (q : ℝ) : Prop :=
  let α := initial μ + gap μ b - a
  ∃ p d : ℝ → ℝ, Integrable p ∧ (∫ t, |p t|) ≤ 3 ∧
    Integrable d ∧ Integrable (fun t => d t ^ 2) ∧ 0.055 * (∫ t, d t ^ 2) ≤ q ∧
    ∀ S : Set ℝ, MeasurableSet S → S ⊆ Icc b 1 →
      (clipped μ b).real S / initial μ = ∫ t in S, h t + α*p t + d t

def excessMass (μ : Measure ℝ) (b : ℝ) := (overflow μ b).real univ / initial μ

theorem discrepancy (P : Profile a b h) (hb : 1/20 ≤ b) (ha : 0 < initial μ)
    (pt : ∀ᵐ t ∂μ.restrict (Ico 0 (1/20)), t = (0:ℝ)) {q : ℝ}
    (hU : Unsmoothed a b h μ q) {S : Set ℝ} (hs : MeasurableSet S) (sub : S ⊆ Icc b 1) :
    |μ.real S - (Profile.measure a h).real S| ≤
      3*|initial μ + gap μ b - a| + 5*√q + |excessMass μ b| := by
  obtain ⟨p,d,hp,pb,hd,hd₂,qb,form⟩ := hU
  let α := initial μ + gap μ b - a
  have e := form S hs sub
  have hi : IntegrableOn (fun t => h t + α*p t) S volume :=
    P.integrable.integrableOn.add ((hp.const_mul α).integrableOn)
  rw [integral_add hi
      hd.integrableOn, integral_add P.integrable.integrableOn (hp.const_mul α).integrableOn,
      integral_const_mul] at e
  have C : (clipped μ b).real S + (overflow μ b).real S = initial μ * μ.real S := by
    have hc := cross_of_point pt hs (sub.trans (Icc_subset_Icc hb le_rfl))
    rw [← hc, measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← add_apply,
      (clipping μ b).1, restrict_apply hs, inter_eq_left.mpr sub]
  have F : μ.real S - (Profile.measure a h).real S =
      α*(∫ t in S, p t) + (∫ t in S, d t) + (overflow μ b).real S / initial μ := by
    rw [terminal_eq P hs sub]
    have cc : (clipped μ b).real S / initial μ + (overflow μ b).real S / initial μ =
        μ.real S := by
      rw [← add_div, C, mul_div_cancel_left₀ _ ha.ne']
    dsimp only [α] at *
    linarith only [e,cc]
  have bp : |∫ t in S, p t| ≤ 3 := by
    refine le_trans ?_ ((integral_mono_measure (Measure.restrict_le_self (s := S))
      (ae_of_all _ (fun t => abs_nonneg (p t))) hp.abs).trans pb)
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ := (volume : Measure ℝ).restrict S) p
  have hsq := square_integral (sub.trans (Icc_subset_Icc P.start.le le_rfl)) hd hd₂
  have hq : 0 ≤ q := le_trans (by positivity : 0 ≤ 0.055 * (∫ t in S, d t)^2)
    ((mul_le_mul_of_nonneg_left hsq (by norm_num)).trans qb)
  have bd : |∫ t in S, d t| ≤ 5*√q := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, mul_pow, Real.sq_sqrt hq]
    linarith only [hsq,qb,hq]
  have bz : |(overflow μ b).real S / initial μ| ≤ |excessMass μ b| := by
    rw [abs_of_nonneg (div_nonneg measureReal_nonneg ha.le)]
    exact le_trans (div_le_div_of_nonneg_right (measureReal_mono (subset_univ S)) ha.le)
      (le_abs_self _)
  rw [F]
  refine (abs_add_le ..).trans (add_le_add ?_ bz)
  refine (abs_add_le ..).trans (add_le_add ?_ bd)
  rw [abs_mul, mul_comm 3]
  exact mul_le_mul_of_nonneg_left bp (abs_nonneg α)

/-- The probability law of the difference of two independent points from
the initial cluster, normalized using its actual mass. -/
def kernel (μ : Measure ℝ) : Measure ℝ :=
  (1 / (initial μ)^2).toNNReal • correlation (μ.restrict (Ico 0 (1/20)))

instance kernel_finite : IsFiniteMeasure (kernel μ) := by
  unfold kernel
  infer_instance

theorem kernel_even (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (kernel μ).map Neg.neg = kernel μ := by
  rw [kernel, Measure.map_smul _ measurable_neg.aemeasurable, correlation_even]

theorem kernel_support (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ᵐ z ∂kernel μ, z ∈ Ioo (-(1/20:ℝ)) (1/20) := by
  unfold kernel
  apply ae_smul_measure
  unfold correlation
  apply (ae_map_iff (by fun_prop) measurableSet_Ioo).mpr
  have hs : ∀ᵐ x ∂μ.restrict (Ico 0 (1/20)), x ∈ Ico (0:ℝ) (1/20) :=
    ae_restrict_mem measurableSet_Ico
  filter_upwards [quasiMeasurePreserving_fst.ae hs, quasiMeasurePreserving_snd.ae hs] with z h₁ h₂
  exact ⟨by linarith [h₁.2,h₂.1], by linarith [h₁.1,h₂.2]⟩

theorem kernel_mass (ha : 0 < initial μ) : (kernel μ).real univ = 1 := by
  rw [kernel, measureReal_nnreal_smul_apply, Real.coe_toNNReal _ (by positivity), correlation,
    measureReal_def, map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
    ← univ_prod_univ, prod_prod, ENNReal.toReal_mul, restrict_apply MeasurableSet.univ, univ_inter]
  change 1 / initial μ ^ 2 * (initial μ * initial μ) = 1
  field_simp

theorem kernel_moment (ha : 0 < initial μ) :
    (∫ t, t^2 ∂kernel μ) = 2 * variance μ := by
  let L := μ.restrict (Ico 0 (1/20))
  let r : ℝ → ℝ := fun x => x-centre μ
  have iu : Integrable (fun x => x) L :=
    (continuous_id.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have ir : Integrable r L := iu.sub (integrable_const _)
  have iq : Integrable (fun x => r x ^ 2) L := by
    have hc : Continuous (fun x => r x ^ 2) := by unfold r; fun_prop
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have mass : L.real univ = initial μ := measureReal_restrict_apply_univ _
  have rm : (∫ x, r x ∂L) = 0 := by
    rw [show r = fun x => x-centre μ from rfl, integral_sub iu (integrable_const _),
      integral_const, mass, smul_eq_mul, centre, mul_div_cancel₀ _ ha.ne', sub_self]
  have e : (fun z : ℝ × ℝ => (z.2-z.1)^2) =
      fun z => (r z.1)^2 + (r z.2)^2 - 2 * (r z.1 * r z.2) := by
    funext z
    dsimp [r]
    ring
  have i₁ : Integrable (fun z : ℝ × ℝ => (r z.1)^2 + (r z.2)^2) (L.prod L) :=
    (iq.comp_fst L).add (iq.comp_snd L)
  rw [kernel, integral_smul_nnreal_measure, NNReal.smul_def, Real.coe_toNNReal _ (by positivity),
    smul_eq_mul, correlation, integral_map (by fun_prop) (by fun_prop)]
  change 1 / initial μ ^ 2 * (∫ z, (z.2-z.1)^2 ∂L.prod L) = _
  rw [e, integral_sub i₁ ((ir.mul_prod ir).const_mul 2), integral_const_mul, integral_prod_mul r r,
    integral_add (iq.comp_fst L) (iq.comp_snd L), integral_fun_fst (fun x => r x ^ 2),
    integral_fun_snd (fun x => r x ^ 2), mass, rm, smul_eq_mul]
  change _ = 2 * ((∫ t, (r t)^2 ∂L) / initial μ)
  field_simp
  ring

def average (μ : Measure ℝ) (Y : ℝ → ℝ) (t : ℝ) := ∫ z, Y (t-z) ∂kernel μ

/-- These are pointwise hypotheses on the function y before averaging.
The bound B is needed only on the indicated interval. -/
def Multiplier (Y : ℝ → ℝ) : Prop :=
  Measurable Y ∧ (∀ t, Y (-t) = Y t) ∧ (∀ t ∈ Icc (0:ℝ) (21/20), 0 ≤ Y t) ∧
  ∃ B : ℝ, ∀ t ∈ Icc (0:ℝ) (21/20), Y t ≤ B

theorem average_properties (hf : Feasible μ) (ha : 0 < initial μ)
    {Y : ℝ → ℝ} (H : Multiplier Y) :
    Measurable (average μ Y) ∧ Integrable (average μ Y) (slack μ) ∧
    (∀ t ∈ Icc (-1:ℝ) 1, 0 ≤ average μ Y t) ∧ (∀ t, average μ Y (-t) = average μ Y t) := by
  obtain ⟨hm,he,hn,B,hB⟩ := H
  have sm : StronglyMeasurable (fun z : ℝ × ℝ => Y (z.1-z.2)) :=
    (hm.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable
  have am : Measurable (average μ Y) := sm.integral_prod_right'.measurable
  have bd (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      ∀ᵐ z ∂kernel μ, 0 ≤ Y (t-z) ∧ Y (t-z) ≤ B := by
    filter_upwards [kernel_support μ] with z hz
    have hh : |t-z| ∈ Icc (0:ℝ) (21/20) :=
      ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [ht.1,hz.2], by linarith [ht.2,hz.1]⟩⟩
    have ey : Y |t-z| = Y (t-z) := by
      rcases le_total 0 (t-z) with l|l
      · rw [abs_of_nonneg l]
      · rw [abs_of_nonpos l, he]
    rw [← ey]
    exact ⟨hn _ hh,hB _ hh⟩
  refine ⟨am,?_,?_,?_⟩
  · apply Integrable.of_bound am.aestronglyMeasurable B
    filter_upwards [slack_support hf] with t ht
    have w : ∀ᵐ z ∂kernel μ, ‖Y (t-z)‖ ≤ B := by
      filter_upwards [bd t ht] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
      exact hz.2
    simpa [average,kernel_mass ha] using norm_integral_le_of_norm_le_const w
  · intro t ht
    exact integral_nonneg_of_ae ((bd t ht).mono (fun _ hw => hw.1))
  intro t
  have eq := integral_map (μ := kernel μ) measurable_neg.aemeasurable
    (hm.comp (measurable_const.sub measurable_id) : Measurable fun z => Y (t-z)).aestronglyMeasurable
  rw [kernel_even] at eq
  change (∫ z, Y (t-z) ∂kernel μ) = ∫ z, Y (t-(-z)) ∂kernel μ at eq
  unfold average
  rw [eq]
  apply integral_congr_ae
  filter_upwards with z
  rw [show -t-z = -(t-(-z)) by ring, he]

/-- Analytic input. An algebraic model relates the integrals of the averaged
multiplier to the cluster, gap and paid excess budgets. `Identity.assemble`
deduces the necessary equality from the model. The gap and excess inputs now use
pointwise estimates, integrated below against the actual restricted cross
measure and its overflow. The mass comparison is a consequence. -/
def Certificate (a b : ℝ) (h : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  let v := variance μ
  let γ := gap μ b
  let α := initial μ + γ - a
  let m := a + ∫ t, h t
  let J := μ.real (Icc 0 1) - m
  let z := excessMass μ b
  0.621922 ≤ initial μ ∧ γ ≤ 0.004416 ∧
  ∃ (Y : ℝ → ℝ) (s C q x y B G E : ℝ),
    let g := average μ Y
    Multiplier Y ∧
    Assembly.row v α s C ∧ 0 ≤ q ∧ 0 ≤ x ∧
    Identity.Decomposition a α γ J m z (∫ t, g t ∂slack μ) (∫ t, g t ∂overflow μ b) B G E ∧
    s+(0.041-0.0158)*q+x+0.25*y ≤ B ∧
    Translation.GapData ((cross μ).restrict (Ioo 0 b)) (initial μ) v C
      (0.010*q + 0.5*x + 0.20*y) (G + γ*q) ∧
    Translation.ExcessData (overflow μ b) (initial μ)
      (0.00894*q + 0.3*x + 0.05*y) (E + 0.00107*q) ∧
    (v = 0 → Unsmoothed a b h μ q)

theorem estimates (P : Profile a b h) (hb : 1/20 ≤ b)
    (hf : Feasible μ) (H : Certificate a b h μ) : Estimates a b h μ := by
  obtain ⟨hl,hu,Y,s,C,q,x,y,B,G,E,hY,row,hq,hx,id,hB,hG,hE,hU⟩ := H
  obtain ⟨hg,hi,hn,he⟩ := average_properties hf (by linarith only [hl]) hY
  refine ⟨hl,hu,s,C,q,x,y,B,G,E,excessMass μ b,
    row,hq,hx,?_,hB,?_,?_,?_⟩
  · have pen := half hf P.start hg hi hn he
    linarith only [Identity.assemble id,pen]
  · have hm : ((cross μ).restrict (Ioo 0 b)).real univ = initial μ * gap μ b := by
      rw [measureReal_restrict_apply_univ, gap_eq,
        mul_div_cancel₀ _ (show initial μ ≠ 0 by linarith only [hl])]
    have pay := Translation.gap (by linarith only [hl]) hm hu hG
    linarith only [pay]
  · have pay := Translation.excess (by linarith only [hl]) hE
    linarith only [pay]
  intro pt hv S hs sub
  exact discrepancy P hb (by linarith only [hl]) pt (hU hv) hs sub

/-- Only one orientation is needed below the cutoff. -/
def Certificates (a b : ℝ) (h : ℝ → ℝ) : Prop :=
  1/20 ≤ b ∧ ∀ μ : Measure ℝ, IsFiniteMeasure μ → Feasible μ → (μ.real (Icc 0 1))^2 ≤ 2.43677664 →
      Certificate a b h μ ∨ Certificate a b h (Reduction.reflect μ)

theorem localize (P : Profile a b h) (H : Certificates a b h) : Localized a b h := by
  intro μ hm hf hs
  rcases H.2 μ hm hf hs with pos|neg
  · exact Or.inl (estimates P H.1 hf pos)
  exact Or.inr (estimates P H.1 (reflect_feasible hf) neg)

end Ruler170.Dual
end
