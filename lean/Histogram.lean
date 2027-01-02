module

public import MeasureGrid
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

/-! # Feasible supported measures from finite grid differences

Smoothing a lattice measure on one side tiles a whole interval by adjacent Lebesgue
cells. A second smoothing preserves the bound on its interior. An atom and a final
strip supply the two end bands.
-/

namespace SparseRulers.Histogram

open MeasureTheory Measure Finset
open scoped ENNReal NNReal

noncomputable abbrev seg (a b : ℝ) : Measure ℝ := volume.restrict (Set.Icc a b)

private theorem shifted (x a b : ℝ) :
    (seg a b).map (fun y ↦ x+y) = seg (x+a) (x+b) := by
  have he : (fun y : ℝ ↦ x+y) ⁻¹' Set.Icc (x+a) (x+b) = Set.Icc a b := by
    ext; simp
  have hr := Measure.restrict_map (μ := (volume:Measure ℝ)) (measurable_const_add x)
    (s := Set.Icc (x+a) (x+b)) measurableSet_Icc
  rw [he, map_add_left_eq_self] at hr
  exact hr.symm

private theorem reflected (a b : ℝ) : (seg a b).map Neg.neg = seg (-b) (-a) := by
  have he : (fun y : ℝ ↦ -y) ⁻¹' Set.Icc (-b) (-a) = Set.Icc a b := by
    ext; simp
  have hr := Measure.restrict_map (μ := (volume:Measure ℝ)) measurable_neg
    (s := Set.Icc (-b) (-a)) measurableSet_Icc
  rw [he, Measure.map_neg_eq_self] at hr
  exact hr.symm

private theorem conv_apply (μ ν : Measure ℝ) [SFinite ν] {E : Set ℝ} (hE : MeasurableSet E) :
    (μ.conv ν) E = ∫⁻ x, ν ((fun y ↦ x+y) ⁻¹' E) ∂μ := by
  rw [Measure.conv, Measure.map_apply measurable_add hE, Measure.prod_apply (measurable_add hE)]
  rfl

private theorem conv_mono {μ ν η ξ : Measure ℝ} [SFinite η] [SFinite ξ]
    (hμ : μ ≤ ν) (hη : η ≤ ξ) : μ.conv η ≤ ν.conv ξ := by
  refine Measure.le_iff.mpr fun E hE ↦ ?_
  rw [conv_apply _ _ hE, conv_apply _ _ hE]
  exact lintegral_mono' hμ fun _ ↦ hη _

private theorem conv_sum {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] (ν : Measure ℝ) [IsFiniteMeasure ν] :
    (∑ i ∈ s, μ i).conv ν = ∑ i ∈ s, (μ i).conv ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Measure.zero_conv]
  | @insert i s hi ih => simp only [sum_insert hi, Measure.add_conv, ih]

private theorem sum_conv {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ν.conv (∑ i ∈ s, μ i) = ∑ i ∈ s, ν.conv (μ i) := by
  rw [Measure.conv_comm, conv_sum]
  exact sum_congr rfl fun i _ ↦ Measure.conv_comm ..

private theorem reflect_sum {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ) :
    (∑ i ∈ s, μ i).map Neg.neg = ∑ i ∈ s, (μ i).map Neg.neg := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [sum_insert hi, Measure.map_add _ _ measurable_neg, ih]

noncomputable abbrev strip (h : ℝ) (j : ℤ) := seg (j*h) (j*h+h)

private theorem strip_pair (h : ℝ) (i j : ℤ) :
    (strip h i).conv ((strip h j).map Neg.neg) = (strip h (i-j)).conv (seg (-h) 0) := by
  have he : (strip h j).map Neg.neg = (dirac (-(j*h))).conv (seg (-h) 0) := by
    rw [Measure.dirac_conv, shifted, reflected]
    congr 1 <;> ring
  rw [he, ← Measure.conv_assoc, Measure.conv_comm (strip h i), Measure.dirac_conv, shifted]
  dsimp only [strip]
  congr 2 <;> push_cast <;> ring

private theorem tile_interval (a h : ℝ) (n : ℕ) :
    seg a (a+n*h) ≤ ∑ i ∈ range n, seg (a+i*h) (a+(i+1)*h) := by
  induction n with
  | zero => simp [seg]
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have hsub : Set.Icc a (a+(n+1)*h) ⊆
        Set.Icc a (a+n*h) ∪ Set.Icc (a+n*h) (a+(n+1)*h) := by
      intro x hx
      exact (le_total x (a+n*h)).elim (fun h ↦ Or.inl ⟨hx.1,h⟩) (fun h ↦ Or.inr ⟨h,hx.2⟩)
    exact (Measure.restrict_mono hsub le_rfl).trans
      ((Measure.restrict_union_le _ _).trans (add_le_add_left ih _))

private theorem interior_average (a b h : ℝ) :
    ENNReal.ofReal h • seg a b ≤ (seg (-h) 0).conv (seg a (b+h)) := by
  refine Measure.le_iff.mpr fun E hE ↦ ?_
  rw [conv_apply _ _ hE, Measure.smul_apply, smul_eq_mul]
  have hs : (seg (-h) 0) Set.univ = ENNReal.ofReal h := by simp [seg, Real.volume_Icc]
  have hm : ∀ᵐ x ∂seg (-h) 0, (seg a b) E ≤ (seg a (b+h)) ((fun y ↦ x+y) ⁻¹' E) := by
    filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) (s := Set.Icc (-h) 0) measurableSet_Icc]
      with x hx
    rw [← Measure.map_apply (measurable_const_add x) hE, shifted]
    apply Measure.restrict_mono _ le_rfl
    exact Set.Icc_subset_Icc (by linarith [hx.2]) (by linarith [hx.1])
  simpa only [lintegral_const, hs, mul_comm] using lintegral_mono_ae hm

/-- The exact signed multiplicity in a finite grid, including repeated site labels. -/
noncomputable def multiplicity {ι : Type*} [Fintype ι] (site : ι → ℕ) (d : ℤ) : ℕ := by
  classical
  exact (univ.filter (fun p : ι × ι ↦ (site p.1:ℤ)-site p.2 = d)).card

private theorem strip_cover {ι : Type*} [Fintype ι] (site : ι → ℕ) (k q : ℕ) (h : ℝ)
    (hc : ∀ d : ℤ, -(k:ℤ) ≤ d → d ≤ k → q ≤ multiplicity site d) :
    (q:ℝ≥0∞) • seg (-(k:ℝ)*h) ((k:ℝ)*h+h) ≤
    ∑ p : ι × ι, strip h ((site p.1:ℤ)-site p.2) := by
  classical
  let row (j : ℕ) : ℤ := (j:ℤ)-k
  let rows := (range (2*k+1)).image row
  let diff (p : ι × ι) : ℤ := (site p.1:ℤ)-site p.2
  have tile : seg (-(k:ℝ)*h) ((k:ℝ)*h+h) ≤ ∑ d ∈ rows, strip h d := by
    have hh := tile_interval (-(k:ℝ)*h) h (2*k+1)
    have high : -(k:ℝ)*h + ((2*k+1:ℕ):ℝ)*h = k*h+h := by push_cast; ring
    rw [high] at hh
    rw [sum_image (fun i _ j _ (he : row i = row j) ↦ by dsimp [row] at he; omega)]
    apply hh.trans_eq
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp [strip, row]; congr 1 <;> push_cast <;> ring
  refine Measure.le_iff.mpr fun E hE ↦ ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  calc
    _ ≤ q * ((∑ d ∈ rows, strip h d) E) := mul_le_mul_right (tile E) _
    _ = ∑ d ∈ rows, (q:ℝ≥0∞)*(strip h d) E := by rw [Measure.finsetSum_apply, mul_sum]
    _ ≤ ∑ d ∈ rows, ∑ p ∈ univ.filter (fun p ↦ diff p = d), (strip h (diff p)) E := by
      refine sum_le_sum fun d hd ↦ ?_
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
      have hlt := mem_range.mp hj
      have hn := hc (row j) (by dsimp [row]; omega) (by dsimp [row]; omega)
      calc
        _ ≤ (multiplicity site (row j):ℕ) * (strip h (row j)) E := by gcongr
        _ = _ := by
          have hsum : (∑ p ∈ univ.filter (fun p ↦ diff p = row j), (strip h (diff p)) E) =
              ∑ _p ∈ univ.filter (fun p ↦ diff p = row j), (strip h (row j)) E :=
            sum_congr rfl fun p hp ↦ by rw [(mem_filter.mp hp).2]
          rw [hsum, sum_const, nsmul_eq_mul]
          rfl
    _ ≤ _ := by
      rw [sum_fiberwise_eq_sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ ↦ bot_le)

noncomputable def base {ι : Type*} [Fintype ι] (site : ι → ℕ) (h : ℝ) :=
  ∑ i, strip h (site i)

private instance {ι : Type*} [Fintype ι] (site : ι → ℕ) (h : ℝ) : IsFiniteMeasure (base site h) := by
  unfold base
  infer_instance

private theorem base_corr {ι : Type*} [Fintype ι] (site : ι → ℕ) (h : ℝ) :
    (base site h).conv ((base site h).map Neg.neg) =
      (∑ p : ι × ι, strip h ((site p.1:ℤ)-site p.2)).conv (seg (-h) 0) := by
  classical
  unfold base
  rw [reflect_sum, conv_sum, conv_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_conv]
  exact sum_congr rfl fun j _ ↦ strip_pair ..

private theorem base_dominates {ι : Type*} [Fintype ι] (site : ι → ℕ) (k q : ℕ) (h : ℝ)
    (hc : ∀ d : ℤ, -(k:ℤ) ≤ d → d ≤ k → q ≤ multiplicity site d) :
    ((q:ℝ≥0∞)*ENNReal.ofReal h) • seg (-(k:ℝ)*h) ((k:ℝ)*h) ≤
      (base site h).conv ((base site h).map Neg.neg) := by
  rw [base_corr]
  calc
    _ = (q:ℝ≥0∞) • (ENNReal.ofReal h • seg (-(k:ℝ)*h) ((k:ℝ)*h)) := (smul_smul ..).symm
    _ ≤ (q:ℝ≥0∞) • ((seg (-h) 0).conv (seg (-(k:ℝ)*h) ((k:ℝ)*h+h))) := by
      exact Measure.le_iff.mpr fun E _ ↦ mul_le_mul_right ((interior_average _ _ h) E) _
    _ = ((q:ℝ≥0∞) • seg (-(k:ℝ)*h) ((k:ℝ)*h+h)).conv (seg (-h) 0) := by
      rw [Measure.conv_comm (seg (-h) 0), Measure.conv_smul_left]
    _ ≤ _ := conv_mono (strip_cover site k q h hc) le_rfl

private theorem scale_pair (a b : ℝ≥0) (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (a • μ).conv (b • ν) = (a*b) • μ.conv ν := by
  change ((a:ℝ≥0∞) • μ).conv ((b:ℝ≥0∞) • ν) = (((a*b:ℝ≥0):ℝ≥0∞) • μ.conv ν)
  rw [Measure.conv_smul_left, Measure.conv_smul_right, smul_smul, ENNReal.coe_mul]

private theorem keep_pair (μ ν η ξ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsFiniteMeasure η] [IsFiniteMeasure ξ] :
    μ.conv η + ν.conv ξ ≤ (μ+ν).conv (η+ξ) := by
  rw [Measure.add_conv, Measure.conv_add, Measure.conv_add]
  calc
    _ = (μ.conv η + 0) + (0 + ν.conv ξ) := by simp
    _ ≤ _ := add_le_add (add_le_add_right (bot_le : (0 : Measure ℝ) ≤ μ.conv ξ) _)
      (add_le_add_left (bot_le : (0 : Measure ℝ) ≤ ν.conv η) _)

noncomputable def patch (a b : ℝ≥0) (t : ℝ) : Measure ℝ :=
  a • Measure.dirac 0 + b • seg t 1

private instance (a b : ℝ≥0) (t : ℝ) : IsFiniteMeasure (patch a b t) := by unfold patch; infer_instance

private theorem patch_dominates (a b : ℝ≥0) (hab : a*b = 1) (t : ℝ) :
    seg (-1) (-t) + seg t 1 ≤ (patch a b t).conv ((patch a b t).map Neg.neg) := by
  unfold patch
  rw [Measure.map_add _ _ measurable_neg, Measure.map_smul _ measurable_neg.aemeasurable,
    Measure.map_smul _ measurable_neg.aemeasurable, reflected,
    Measure.map_dirac' measurable_neg, neg_zero, add_comm (a • Measure.dirac 0) (b • seg (-1) (-t))]
  apply le_trans _ (keep_pair _ _ _ _)
  rw [scale_pair,scale_pair,Measure.dirac_zero_conv, Measure.conv_dirac_zero,hab,mul_comm b a,hab,one_smul]
  simp

private theorem interval_parts (t : ℝ) :
    seg (-1) 1 ≤ seg (-t) t + (seg (-1) (-t) + seg t 1) := by
  have hs : Set.Icc (-1:ℝ) 1 ⊆ Set.Icc (-t) t ∪ (Set.Icc (-1) (-t) ∪ Set.Icc t 1) := by
    intro x hx
    rcases le_total x (-t) with h | h
    · exact Or.inr (Or.inl ⟨hx.1,h⟩)
    rcases le_total x t with h' | h'
    · exact Or.inl ⟨h,h'⟩
    · exact Or.inr (Or.inr ⟨h',hx.2⟩)
  exact (Measure.restrict_mono hs (le_refl (volume : Measure ℝ))).trans
    ((Measure.restrict_union_le _ _).trans (add_le_add_right (Measure.restrict_union_le _ _) _))

private theorem seg_supported {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    seg a b (Set.Icc (0:ℝ) 1)ᶜ = 0 := by
  rw [Measure.restrict_apply measurableSet_Icc.compl]
  have he : (Set.Icc (0:ℝ) 1)ᶜ ∩ Set.Icc a b = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx,hy⟩ ↦ hx (Set.Icc_subset_Icc ha hb hy)
  rw [he, measure_empty]

/-- A grid with at least q ordered pairs at each signed lag through k gives a feasible
measure. Its mass includes the complete terminal-band correction. -/
theorem grid_measure {ι : Type*} [Fintype ι] {m k q : ℕ} (hm : 0 < m) (hk : k < m) (hq : 0 < q)
    (site : ι → ℕ) (hb : ∀ i, site i < m)
    (hc : ∀ d : ℤ, -(k:ℤ) ≤ d → d ≤ k → q ≤ multiplicity site d) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ Feasible μ ∧ μ.real (Set.Icc 0 1) ≤
      Fintype.card ι / Real.sqrt ((m:ℝ)*q) + 2*Real.sqrt (1-(k:ℝ)/m) := by
  classical
  let h : ℝ := 1/m
  let t := (k:ℝ)*h
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hh : 0 < h := by dsimp [h]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t < 1 := by
    dsimp [t,h]; rw [mul_one_div, div_lt_one hm']; exact_mod_cast hk
  let a : ℝ≥0 := ⟨Real.sqrt (1-t), Real.sqrt_nonneg _⟩
  have ha : 0 < (a:ℝ) := Real.sqrt_pos.mpr (sub_pos.mpr ht')
  let b := a⁻¹
  let u : ℝ≥0 := ⟨(Real.sqrt ((q:ℝ)*h))⁻¹, by positivity⟩
  let g := base site h
  let μ := u • g + patch a b t
  have hab : a*b=1 := mul_inv_cancel₀ (show a ≠ 0 by exact_mod_cast ha.ne')
  have hbody : seg (-t) t ≤ (u • g).conv ((u • g).map Neg.neg) := by
    rw [Measure.map_smul _ measurable_neg.aemeasurable, scale_pair]
    have hscale : (((u*u:ℝ≥0):ℝ≥0∞) * ((q:ℝ≥0∞)*ENNReal.ofReal h)) = 1 := by
      have hrs : ((u:ℝ)*(u:ℝ))*((q:ℝ)*h)=1 := by
        rw [show (u:ℝ) = (Real.sqrt ((q:ℝ)*h))⁻¹ from rfl, ← mul_inv, ← sq, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
      have he := congrArg ENNReal.ofReal hrs
      simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ (u:ℝ)*(u:ℝ)), ENNReal.ofReal_mul u.coe_nonneg,
        ENNReal.ofReal_mul (Nat.cast_nonneg (α := ℝ) q), ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one, ENNReal.coe_mul] using he
    have hdom := base_dominates site k q h hc
    have hle := (Measure.le_iff.mpr fun E _ ↦ mul_le_mul_right (hdom E) (((u*u:ℝ≥0):ℝ≥0∞)) :
      (((u*u:ℝ≥0):ℝ≥0∞) • (((q:ℝ≥0∞)*ENNReal.ofReal h) • seg (-(k:ℝ)*h) t)) ≤
        ((u*u:ℝ≥0):ℝ≥0∞) • g.conv (g.map Neg.neg))
    simpa only [smul_smul, hscale, one_smul, neg_mul, t] using! hle
  have hsup : g (Set.Icc (0:ℝ) 1)ᶜ = 0 := by
    rw [show g = ∑ i, strip h (site i) from rfl, Measure.finsetSum_apply]
    refine sum_eq_zero fun i _ ↦ seg_supported (by push_cast; positivity) ?_
    have hx : ((site i:ℝ)+1)*h ≤ 1 := by
      dsimp [h]; rw [mul_one_div, div_le_one hm']; exact_mod_cast hb i
    push_cast
    linarith only [hx]
  have huniv : g.real Set.univ = (Fintype.card ι:ℝ)*h := by
    simp only [measureReal_def, g,base,Measure.finsetSum_apply,strip,seg,Measure.restrict_apply_univ,
      Real.volume_Icc,add_sub_cancel_left,sum_const,card_univ,nsmul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal hh.le]
  refine ⟨μ, inferInstanceAs (IsFiniteMeasure (u • base site h + patch a b t)), ⟨?_,?_⟩,?_⟩
  · simp [μ,patch,hsup,Measure.add_apply,Measure.smul_apply,seg_supported ht le_rfl]
  · rw [show μ = u • g + patch a b t from rfl, Measure.map_add _ _ measurable_neg]
    exact (interval_parts t).trans ((add_le_add hbody (patch_dominates a b hab t)).trans
      (keep_pair (u • g) (patch a b t) ((u • g).map Neg.neg) ((patch a b t).map Neg.neg)))
  · apply (measureReal_mono (Set.subset_univ _)).trans
    have hmseg : (seg t 1).real Set.univ = 1-t := by
      simp [measureReal_def, seg, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht'.le)]
    have cost : μ.real Set.univ = (u:ℝ)*((Fintype.card ι:ℝ)*h)+(a:ℝ)+(b:ℝ)*(1-t) := by
      dsimp only [μ,patch]
      have add (A B : Measure ℝ) [IsFiniteMeasure A] [IsFiniteMeasure B] :
          (A+B).real Set.univ = A.real Set.univ+B.real Set.univ := measureReal_add_apply
      simp [add, measureReal_nnreal_smul_apply, huniv,hmseg, add_assoc]
    rw [cost]
    have fringe : (b:ℝ)*(1-t) = a := by
      rw [← Real.sq_sqrt (sub_nonneg.mpr ht'.le)]
      change (a:ℝ)⁻¹*a^2=a
      field_simp
    have main : (u:ℝ)*((Fintype.card ι:ℝ)*h) = Fintype.card ι / Real.sqrt ((m:ℝ)*q) := by
      rw [show (u:ℝ) = (Real.sqrt ((q:ℝ)*h))⁻¹ from rfl]
      dsimp [h]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity)]
      have rpos := Real.sqrt_pos.mpr hq'
      have mpos := Real.sqrt_pos.mpr hm'
      have m2 := Real.sq_sqrt hm'.le
      simp only [Real.sqrt_one]
      field_simp
      nlinarith only [m2]
    rw [fringe,main]
    rw [show (a:ℝ) = Real.sqrt (1-t) from rfl]
    dsimp [t,h]
    rw [mul_one_div]
    linarith

end SparseRulers.Histogram

#print axioms SparseRulers.Histogram.grid_measure
