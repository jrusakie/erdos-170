module

public import Ruler170.WeightLimit

/-!
# Results of the article, stated without external hypotheses

Every theorem below carries the number of a result in the article. Its
hypotheses are those printed there. No table, residual estimate, covering or
numerical interval is assumed. The proofs use the library. They add an
elementary argument for the strict inequalities in Theorem 3.1(ii) and
Proposition 3.5, and the exact autocorrelation (3.11).

`Candidate a b h` is the window with the first equation, `Adjoint a b h w` the
second equation, and `Solution a b h w` adds the third. The theorems `candidate`
and `system` write them out. All functions are extended by zero off `[b,1]`.
From `limit_eq` on, `c` is any real number to which `F N / √N` tends.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology ENNReal

namespace Erdos170.Article
open Ruler170 Ruler170.Stationary Ruler170.Reduction
open Ruler170.Exact.Short (seed)

variable {a b : ℝ} {h w : ℝ → ℝ}

/-! ## The reference solution -/

/-- The window (3.6) and the first equation (3.1). The comparison function (3.5)
is `model`. -/
theorem candidate : Candidate a b h ↔
    (|a - 0.6266| ≤ 0.017 ∧ 0.160103 ≤ b ∧ b ≤ 0.160297 ∧
      ∀ t ∈ Icc (0:ℝ) 1, |h t - model t| ≤ 0.017) ∧
    ContinuousOn h (Icc b 1) ∧ (∀ t, t ∉ Icc b 1 → h t = 0) ∧ h b = 0 ∧
      ∀ t ∈ Icc b 1, a * h t + (∫ x, h x * h (x+t)) = 1 :=
  ⟨fun A ↦ ⟨⟨A.atom,A.start.1,A.start.2,A.close⟩,A.cont,A.off,A.boundary,A.eqn⟩,
    fun ⟨⟨u,l,r,v⟩,k,o,z,q⟩ ↦ ⟨u,⟨l,r⟩,v,o,k,z,q⟩⟩

/-- The complete system. The equations (3.2) and (3.3) are added for a bounded
Borel function `w`. -/
theorem system : Solution a b h w ↔ Candidate a b h ∧
    (Measurable w ∧ (∃ K : ℝ, ∀ x, |w x| ≤ K) ∧ (∀ x, x ∉ Icc b 1 → w x = 0) ∧
      ∀ x ∈ Icc b 1, a * w x + (∫ t, w t * (h (x-t) + h (x+t))) = 1) ∧
    (∫ t, w t * h t) = 1 :=
  ⟨fun ⟨A,d,e⟩ ↦ ⟨A,⟨d.meas,d.bdd,d.off,d.eqn⟩,(sub_eq_zero.mp e).symm⟩,
    fun ⟨A,⟨m,n,o,q⟩,e⟩ ↦ ⟨A,⟨n,m,o,q⟩,sub_eq_zero.mpr e.symm⟩⟩

/-- **Theorem 1.1.** One solution in the window, and its mass is the limit. -/
theorem main : ∃ a b h w, Solution a b h w ∧
    (∀ a' b' h' w', Solution a' b' h' w' → a' = a ∧ b' = b ∧ h' = h ∧ w' = w) ∧
    Tendsto (fun N ↦ F N / √N) atTop (𝓝 (a + ∫ t in Icc b 1, h t)) :=
  erdos170.integral_limit

/-- All estimates on the fixed trial functions are theorems of the library. -/
theorem data : Arc seed.val Enclose.dual.val Enclose.slope.val :=
  Enclose.verified_residuals.narrow.toTables.arc

theorem width (S : Solution a b h w) : 1-2*b < 2*a^2 :=
  Profile.window S.1.atom (axis_bounds S.1.start).1

/-- Compare two lags of the autocorrelation. One interval of strict inequality suffices. -/
theorem phi_lt (p : Profile a b h) (width : 1-2*b < 2*a^2) {t r l u : ℝ}
    (htr : t ≤ r) (hr : 0 ≤ t) (hlu : l < u)
    (gap : ∀ z ∈ Ioo l u, h (z-r) < h (z-t) ∧ 0 < h z) : phi h r < phi h t := by
  have shift (q : ℝ) : phi h q = ∫ z, h (z-q) * h z := by
    unfold phi
    rw [← integral_sub_right_eq_self (fun x ↦ h x * h (x+q)) q]
    simp only [sub_add_cancel]
  have hi (q : ℝ) : Integrable (fun z ↦ h (z-q) * h z) := by simpa using p.prod_integrable q 0
  rw [shift r,shift t,← sub_pos,← integral_sub (hi t) (hi r)]
  have nn : 0 ≤ fun z ↦ h (z-t) * h z - h (z-r) * h z := fun z ↦ by
    change 0 ≤ h (z-t) * h z - h (z-r) * h z
    by_cases hz : z ≤ 1
    · rw [← sub_mul]
      exact mul_nonneg (sub_nonneg.mpr (p.monotone width (show z-r ≤ 1 by linarith)
        (show z-t ≤ 1 by linarith) (by linarith))) (p.nonneg z)
    · simp [p.off z (fun he ↦ hz he.2)]
  rw [integral_pos_iff_support_of_nonneg nn ((hi t).sub (hi r))]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo l u) fun z hz ↦ ?_)
  · rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlu)
  · rw [Function.mem_support,← sub_mul]
    exact (mul_pos (sub_pos.mpr (gap z hz).1) (gap z hz).2).ne'

/-- The density is positive to the right of the free boundary. At a last zero
beyond the boundary the equation would give two lags with the same value. -/
theorem positive (p : Profile a b h) (width : 1-2*b < 2*a^2) {t : ℝ} (ht : t ∈ Ioc b 1) :
    0 < h t := by
  refine (p.nonneg t).lt_of_ne' fun e ↦ ?_
  have hc : IsCompact (Icc b 1 ∩ h ⁻¹' {0}) := isCompact_Icc.of_isClosed_subset
    (p.cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨r,⟨hr,zr⟩,last⟩ := hc.exists_isGreatest ⟨t,Ioc_subset_Icc_self ht,e⟩
  have zr : h r = 0 := zr
  have br : b < r := ht.1.trans_le (last ⟨Ioc_subset_Icc_self ht,e⟩)
  have low (z : ℝ) (hz : z ≤ r) : h z = 0 :=
    le_antisymm ((p.monotone width (hz.trans hr.2) hr.2 hz).trans_eq zr) (p.nonneg z)
  have high (z : ℝ) (hz : r < z) (hz' : z ≤ 1) : 0 < h z :=
    (p.nonneg z).lt_of_ne' fun e ↦ hz.not_ge (last ⟨⟨br.le.trans hz.le,hz'⟩,e⟩)
  have short : r < 1-b := lt_of_not_ge fun H ↦ by
    have E := p.flat H hr.2
    rw [zr] at E
    exact (one_div_pos.mpr p.atom).ne E
  have E := p.eqn b ⟨le_rfl,by linarith [p.half]⟩
  have E' := p.eqn r hr
  rw [p.boundary,mul_zero,zero_add] at E
  rw [zr,mul_zero,zero_add] at E'
  have H := phi_lt p width br.le p.start.le (l := r+b) (u := min (2*r) 1)
    (lt_min (by linarith) (by linarith)) fun z hz ↦ by
      have h₁ := hz.1
      have h₂ := hz.2.trans_le (min_le_left _ _)
      have h₃ := hz.2.trans_le (min_le_right _ _)
      rw [low (z-r) (by linarith)]
      exact ⟨high _ (by linarith) (by linarith [p.start]),high _ (by linarith [p.start]) h₃.le⟩
  linarith only [E,E',H]

/-- The autocorrelation exceeds one at every lag below the free boundary. -/
theorem slack (p : Profile a b h) (width : 1-2*b < 2*a^2) {t : ℝ} (ht : |t| < b) :
    1 < phi h t := by
  have key (r : ℝ) (hr : 0 ≤ r) (hr' : r < b) : 1 < phi h r := by
    have E := p.eqn b ⟨le_rfl,by linarith [p.half]⟩
    rw [p.boundary,mul_zero,zero_add] at E
    rw [← E]
    refine phi_lt p width hr'.le hr (l := b+r) (u := 2*b) (by linarith) fun z hz ↦ ?_
    have h₁ := hz.1
    have h₂ := hz.2
    rw [p.off (z-b) (fun H ↦ by linarith [H.1])]
    exact ⟨positive p width ⟨by linarith,by linarith [p.half]⟩,
      positive p width ⟨by linarith,by linarith [p.half]⟩⟩
  rcases le_total 0 t with e|e
  · rw [abs_of_nonneg e] at ht
    exact key t e ht
  · rw [abs_of_nonpos e] at ht
    rw [← Profile.phi_even]
    exact key _ (neg_nonneg.mpr e) ht

/-- **Theorem 3.1(i)--(iii).** Existence and uniqueness, signs, and the four enclosures. -/
theorem reference : ∃ a b h w, Solution a b h w ∧
    (∀ a' b' h' w', Solution a' b' h' w' → a' = a ∧ b' = b ∧ h' = h ∧ w' = w) ∧
    (∀ v, Adjoint a b h v → v = w) ∧ ContinuousOn w (Icc b 1) ∧
    (∀ t ∈ Ioc b 1, 0 < h t) ∧ (∀ t ∈ Icc (1-b) 1, h t = 1/a) ∧ (∀ t ∈ Icc b 1, 0 < w t) ∧
    |a - 0.6266007736100923862551236322077038| < 8.5e-34 ∧
    |b - 0.160197160517235491630022977709941| < 1.6e-33 ∧
    |a + (∫ t in Icc b 1, h t) - 1.5610178211032992034381358678503554035819193| < 3.2e-43 ∧
    |(a + ∫ t in Icc b 1, h t)^2 - 2.43677663780209183593473984689836487345132| < 1.3e-42 := by
  obtain ⟨a,b,h,w,S,_⟩ := erdos170.restricted_profile
  refine ⟨a,b,h,w,S,fun _ _ _ _ T ↦ data.unique T S,
    fun v d ↦ (data.dual.exists_unique S.1).unique d S.2.1,S.2.1.cont S.1,
    fun t ht ↦ positive S.1.profile (width S) ht,fun t ht ↦ S.1.profile.flat ht.1 ht.2,
    (data.dual.comparison S.1 S.2.1).1,?_⟩
  obtain ⟨l,u,l',u',_⟩ := data.locate S
  have C := erdos170.candidate
  rw [← Ruler170.Exact.Short.integral_value S]
  refine ⟨?_,?_,by simpa only [printed] using C.2.2.2.2.1,
    by simpa only [printedSq] using C.2.2.2.2.2.1⟩
  · unfold a₀ at l u
    rw [abs_lt]
    constructor <;> norm_num at l u ⊢ <;> linarith
  · unfold b₀ at l' u'
    rw [abs_lt]
    constructor <;> norm_num at l' u' ⊢ <;> linarith

/-- **Theorem 3.1(iv).** The branch of solutions of the first equation, one for
each free boundary in the window, and the quadratic excess of its mass over the
stationary mass. The constant here is `0.45`. The analytic proof gives `1.179`. -/
theorem branch : ∃ (A : ℝ → ℝ) (f : ℝ → ℝ → ℝ),
    (∀ s ∈ Icc (0.160103:ℝ) 0.160297, Candidate (A s) s (f s) ∧
      ∀ x v, Candidate x s v → x = A s ∧ v = f s) ∧
    ContinuousOn A (Icc 0.160103 0.160297) ∧ StrictAntiOn A (Icc 0.160103 0.160297) ∧
    ∀ a b h w, Solution a b h w → ∀ s ∈ Icc (0.160103:ℝ) 0.160297,
      a + (∫ t in Icc b 1, h t) + 0.45*(A s - a)^2 ≤ A s + ∫ t in Icc s 1, f s t := by
  have all (s : ℝ) : ∃ a f, s ∈ axis →
      Candidate a s f ∧ ∀ x v, Candidate x s v → x = a ∧ v = f := by
    by_cases hs : s ∈ axis
    · obtain ⟨a,f,H⟩ := data.dual.base.existence hs
      exact ⟨a,f,fun _ ↦ H⟩
    · exact ⟨0,0,fun H ↦ (hs H).elim⟩
  choose A f H using all
  have steps {s r : ℝ} (hs : s ∈ axis) (hr : r ∈ axis) (l : s ≤ r) :
      (r-s)/3 ≤ A s-A r ∧ A s-A r ≤ r-s := by
    obtain ⟨u,v,_⟩ := data.slope.ordered (H s hs).1 (H r hr).1 l
    exact ⟨u,v⟩
  have total {x s : ℝ} {g : ℝ → ℝ} (p : Candidate x s g) : mass x g = x + ∫ t in Icc s 1, g t := by
    rw [mass,setIntegral_eq_integral_of_forall_compl_eq_zero p.off]
  refine ⟨A,f,H,?_,fun s hs r hr l ↦ ?_,fun a b h w S s hs ↦ ?_⟩
  · have L : LipschitzOnWith 1 A axis := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul]
      rcases le_total x y with l|l
      · obtain ⟨u,v⟩ := steps hx hy l
        rw [abs_of_nonneg (by linarith),abs_of_nonpos (by linarith)]
        linarith
      · obtain ⟨u,v⟩ := steps hy hx l
        rw [abs_of_nonpos (by linarith),abs_of_nonneg (by linarith)]
        linarith
    exact L.continuousOn
  · linarith only [(steps hs hr l.le).1,l]
  · rw [← total S.1,← total (H s hs).1]
    exact data.strong S (H s hs).1

/-! ## The reference measure -/

private theorem reflect_density {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (volume.withDensity f).map Neg.neg = volume.withDensity (fun x ↦ f (-x)) := by
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  have hn : Measurable (fun x ↦ g (-x)) := hg.comp measurable_neg
  have he : Measurable (fun x ↦ f (-x)) := hf.comp measurable_neg
  rw [lintegral_map hg measurable_neg,
    lintegral_withDensity_eq_lintegral_mul _ hf hn,
    lintegral_withDensity_eq_lintegral_mul _ he hg,
    ← lintegral_neg_eq_self ((fun x ↦ f (-x)) * g)]
  simp

/-- The absolutely continuous part of the autocorrelation at each lag. -/
theorem density_identity (p : Profile a b h) (t : ℝ) :
    a*h (-t) + (a*h t + phi h t) =
      (Icc (-1:ℝ) 1).indicator 1 t + (Ioo (-b) b).indicator (fun t ↦ phi h t - 1) t := by
  have key (s : ℝ) (hs : 0 ≤ s) : a*h (-s) + (a*h s + phi h s) =
      (Icc (-1:ℝ) 1).indicator 1 s + (Ioo (-b) b).indicator (fun t ↦ phi h t - 1) s := by
    have hb := p.start
    have hb' := p.half
    rw [p.off (-s) (fun H ↦ by linarith [H.1]),mul_zero,zero_add]
    by_cases h₁ : s < b
    · rw [p.off s (fun H ↦ h₁.not_ge H.1),mul_zero,zero_add,
        indicator_of_mem (show s ∈ Icc (-1:ℝ) 1 from ⟨by linarith,by linarith⟩),
        indicator_of_mem (show s ∈ Ioo (-b) b from ⟨by linarith,h₁⟩),Pi.one_apply]
      ring
    have h₁ := le_of_not_gt h₁
    rw [indicator_of_notMem (show s ∉ Ioo (-b) b from fun H ↦ h₁.not_gt H.2),add_zero]
    by_cases h₂ : s ≤ 1
    · rw [p.eqn s ⟨h₁,h₂⟩,indicator_of_mem (show s ∈ Icc (-1:ℝ) 1 from ⟨by linarith,h₂⟩),
        Pi.one_apply]
    have h₂ := lt_of_not_ge h₂
    have z : phi h s = 0 := by
      have eq : (fun x : ℝ ↦ h x * h (x+s)) = fun _ ↦ 0 := by
        funext x
        by_cases hx : x ∈ Icc b 1
        · rw [p.off (x+s) (fun H ↦ by linarith [H.2,hx.1]),mul_zero]
        · rw [p.off x hx,zero_mul]
      rw [phi,eq,integral_zero]
    rw [p.off s (fun H ↦ h₂.not_ge H.2),z,
      indicator_of_notMem (show s ∉ Icc (-1:ℝ) 1 from fun H ↦ h₂.not_ge H.2)]
    ring
  have even {l : ℝ} {g : ℝ → ℝ} (I : Set ℝ) (hI : ∀ x, -x ∈ I ↔ x ∈ I) (hg : ∀ x, g (-x) = g x) :
      I.indicator g (-l) = I.indicator g l := by
    by_cases hl : l ∈ I
    · rw [indicator_of_mem hl,indicator_of_mem ((hI l).mpr hl),hg]
    · rw [indicator_of_notMem hl,indicator_of_notMem (fun H ↦ hl ((hI l).mp H))]
  rcases le_total 0 t with e|e
  · exact key t e
  have H := key (-t) (neg_nonneg.mpr e)
  rw [neg_neg,Profile.phi_even,
    even (Icc (-1) 1) (fun x ↦ by simp only [mem_Icc]; constructor <;> rintro ⟨_,_⟩ <;>
      constructor <;> linarith) (fun _ ↦ rfl),
    even (Ioo (-b) b) (fun x ↦ by simp only [mem_Ioo]; constructor <;> rintro ⟨_,_⟩ <;>
      constructor <;> linarith) (fun x ↦ by rw [Profile.phi_even])] at H
  linarith only [H]

/-- **Equation (3.11).** The autocorrelation is a square atom at zero, Lebesgue
measure on `[-1,1]`, and the waste, which has density `phi h - 1` on `(-b,b)`. -/
theorem autocorrelation (p : Profile a b h) (width : 1-2*b < 2*a^2) :
    (Profile.measure a h).conv ((Profile.measure a h).map (fun x ↦ -x)) =
      ENNReal.ofReal (a^2) • Measure.dirac 0 + volume.restrict (Icc (-1:ℝ) 1) +
      volume.withDensity (fun t ↦
        ENNReal.ofReal ((Ioo (-b) b).indicator (fun t ↦ phi h t - 1) t)) := by
  have hf : Measurable (Profile.density h) := p.measurable.ennreal_ofReal
  have hg : Measurable (fun x ↦ Profile.density h (-x)) := hf.comp measurable_neg
  have fm := p.finite
  have fν : IsFiniteMeasure (volume.withDensity (Profile.density h)) :=
    isFiniteMeasure_of_le (Profile.measure a h) (Measure.le_add_left le_rfl)
  have fξ : IsFiniteMeasure (volume.withDensity (fun x ↦ Profile.density h (-x))) := by
    rw [← reflect_density hf]
    infer_instance
  have he (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      (a.toNNReal • Measure.dirac 0 : Measure ℝ).conv ρ = ENNReal.ofReal a • ρ := by
    change (ENNReal.ofReal a • Measure.dirac 0).conv ρ = _
    rw [Measure.conv_smul_left,Measure.dirac_zero_conv]
  have atom : (ENNReal.ofReal a • (a.toNNReal • Measure.dirac 0) : Measure ℝ) =
      ENNReal.ofReal (a^2) • Measure.dirac 0 := by
    change ENNReal.ofReal a • (ENNReal.ofReal a • Measure.dirac 0) = _
    rw [smul_smul,← ENNReal.ofReal_mul p.atom.le,← sq]
  have ms : Measurable (ENNReal.ofReal a • Profile.density h) := measurable_const.smul hf
  have mt : Measurable (ENNReal.ofReal a • fun x ↦ Profile.density h (-x)) :=
    measurable_const.smul hg
  change (Profile.measure a h).conv ((Profile.measure a h).map Neg.neg) = _
  unfold Profile.measure
  rw [Measure.map_add _ _ measurable_neg,Measure.map_smul _ measurable_neg.aemeasurable,
    Measure.map_dirac' measurable_neg,neg_zero,reflect_density hf,
    Measure.add_conv,Measure.conv_add,Measure.conv_add,he,he,
    Measure.conv_comm _ (a.toNNReal • Measure.dirac 0),he,
    conv_withDensity_eq_lconvolution hf hg,funext p.convolution_density,
    atom,add_assoc,add_assoc]
  congr 1
  rw [← withDensity_smul _ hg,← withDensity_smul _ hf,
    ← withDensity_indicator_one measurableSet_Icc,
    ← withDensity_add_left ms,← withDensity_add_left mt,
    ← withDensity_add_left (measurable_one.indicator measurableSet_Icc)]
  congr 1
  funext t
  have pos (x : ℝ) : 0 ≤ a*h x := mul_nonneg p.atom.le (p.nonneg x)
  have hphi : 0 ≤ phi h t := integral_nonneg fun x ↦ mul_nonneg (p.nonneg _) (p.nonneg _)
  have one : 0 ≤ (Icc (-1:ℝ) 1).indicator (1 : ℝ → ℝ) t :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) t
  have waste : 0 ≤ (Ioo (-b) b).indicator (fun t ↦ phi h t - 1) t :=
    indicator_nonneg (fun s hs ↦ sub_nonneg.mpr (slack p width (abs_lt.mpr hs)).le) t
  have E := congrArg ENNReal.ofReal (density_identity p t)
  rw [ENNReal.ofReal_add (pos _) (add_nonneg (pos _) hphi),ENNReal.ofReal_add (pos _) hphi,
    ENNReal.ofReal_add one waste,ENNReal.ofReal_mul p.atom.le,ENNReal.ofReal_mul p.atom.le] at E
  have i : (Icc (-1:ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) t =
      ENNReal.ofReal ((Icc (-1:ℝ) 1).indicator 1 t) := by
    by_cases ht : t ∈ Icc (-1:ℝ) 1
    · rw [indicator_of_mem ht,indicator_of_mem ht,Pi.one_apply,Pi.one_apply,ENNReal.ofReal_one]
    · rw [indicator_of_notMem ht,indicator_of_notMem ht,ENNReal.ofReal_zero]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Profile.density]
  rw [i]
  exact E

/-- **Proposition 3.5.** Strict slack, the exact autocorrelation, feasibility and mass. -/
theorem feasible (S : Solution a b h w) :
    (∀ t, |t| < b → 1 < phi h t) ∧
    (Profile.measure a h).conv ((Profile.measure a h).map (fun x ↦ -x)) =
      ENNReal.ofReal (a^2) • Measure.dirac 0 + volume.restrict (Icc (-1:ℝ) 1) +
      volume.withDensity (fun t ↦
        ENNReal.ofReal ((Ioo (-b) b).indicator (fun t ↦ phi h t - 1) t)) ∧
    IsFiniteMeasure (Profile.measure a h) ∧ SparseRulers.Feasible (Profile.measure a h) ∧
    (Profile.measure a h).real (Icc 0 1) = a + ∫ t in Icc b 1, h t := by
  have P := S.1.profile
  refine ⟨fun t ht ↦ slack P (width S) ht,autocorrelation P (width S),P.finite,
    P.feasible (width S),?_⟩
  rw [P.mass,setIntegral_eq_integral_of_forall_compl_eq_zero S.1.off]

/-- **Theorem 1.1, Corollary 3.6, Corollary 10.3 and the conclusion of Theorem 5.1.**
The stationary mass is the limit and the least feasible mass. Exactly two
measures attain it. The comparison allows every finite feasible measure. -/
theorem minimum (S : Solution a b h w) :
    Tendsto (fun N ↦ F N / √N) atTop (𝓝 (a + ∫ t in Icc b 1, h t)) ∧
    (∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      a + (∫ t in Icc b 1, h t) ≤ μ.real (Icc 0 1)) ∧
    {μ : Measure ℝ | IsFiniteMeasure μ ∧ SparseRulers.Feasible μ ∧
        μ.real (Icc 0 1) = a + ∫ t in Icc b 1, h t} =
      {Profile.measure a h, reflect (Profile.measure a h)} ∧
    Profile.measure a h ≠ reflect (Profile.measure a h) := by
  rw [← Ruler170.Exact.Short.integral_value S]
  exact ⟨erdos170.restricted_limit,erdos170.restricted_lower,erdos170.minimizers S,
    erdos170.distinct_profiles S⟩

/-! ## Evaluation

From here on `c` is the limit in the problem. -/

variable {c : ℝ} (hc : Tendsto (fun N ↦ F N / √N) atTop (𝓝 c))
include hc

theorem limit_eq : c = Ruler170.Exact.Short.answer :=
  tendsto_nhds_unique hc erdos170.restricted_limit

theorem limit_eq_number : c = number :=
  (limit_eq hc).trans ((Ruler170.Exact.Short.value_iff number).mp data.number_spec.1).symm

theorem limit_eq_least : c = SparseRulers.Reference.rulerConstant :=
  (limit_eq hc).trans erdos170.restricted_constant.symm

/-- **Theorem M.1(ii).** The finite formula on the fixed trial, at every order. -/
theorem evaluation (n : ℕ) : |Series.algorithm seed.val n - c| < (1/2:ℝ)^n := by
  rw [limit_eq_number hc]
  exact Enclose.verified_residuals.narrow.accuracy n

/-- **Theorem M.2.** The signed expansion, with `v_n = code n` and `e_n = bit n`.
The bit cost is proved in the article. -/
theorem equation_series :
    (∀ n, Series.code seed.val n =
        ⌊(2:ℝ)^n * Series.algorithm seed.val (n+32) + 1/2⌋ ∧
      Series.bit seed.val n = Series.code seed.val (n+1) - 2*Series.code seed.val n ∧
      (Series.bit seed.val n = -1 ∨ Series.bit seed.val n = 0 ∨ Series.bit seed.val n = 1)) ∧
    HasSum (fun n ↦ (Series.bit seed.val n:ℝ)/2^(n+1)) (c-2) ∧
    Summable (fun n ↦ |(Series.bit seed.val n:ℝ)/2^(n+1)|) ∧
    ∀ n : ℕ, |2 + ∑ i ∈ Finset.range n, (Series.bit seed.val i:ℝ)/2^(i+1) - c| <
      (1/2+1/2^32)/2^n := by
  have T := Enclose.verified_residuals.narrow
  rw [limit_eq_number hc]
  refine ⟨fun n ↦ ⟨rfl,rfl,?_⟩,T.series,T.series.summable.abs,fun n ↦ ?_⟩
  · have := T.ternary n
    omega
  · have E := T.digits n
    unfold Series.summand at E
    rw [E]
    exact (T.error n).trans_eq (by norm_num)

/-- **Theorem M.3.** Blocks of one or two terms. The input is any sequence of
approximations with the stated accuracy. Here `place A i` is the index `j_i`,
`integer A i` the numerator `k_i` and `block A i` the sum `D_i`. The integers
`Arithmetic.u` and `Arithmetic.delta` are those of the earlier series. -/
theorem regroup (A : ℕ → ℝ) (hA : ∀ k, |A k - c| < (1/2:ℝ)^k) :
    Regroup.place A 0 = 0 ∧ Regroup.integer A 0 = 2 ∧
    (∀ i, Regroup.place A (i+1) = Regroup.place A i + 1 ∨
      Regroup.place A (i+1) = Regroup.place A i + 2) ∧
    (∀ i, Regroup.integer A i = (Arithmetic.u (Regroup.place A i):ℤ) ∧
      Regroup.integer A i = Series.code seed.val (Regroup.place A i)) ∧
    (∀ i, Regroup.block A i = Regroup.integer A (i+1) / (2:ℝ)^Regroup.place A (i+1) -
        Regroup.integer A i / (2:ℝ)^Regroup.place A i ∧
      Regroup.block A i =
        ∑ n ∈ Finset.Ico (Regroup.place A i) (Regroup.place A (i+1)),
          (Arithmetic.delta n:ℝ)/2^(n+1) ∧
      Regroup.block A i =
        ∑ n ∈ Finset.Ico (Regroup.place A i) (Regroup.place A (i+1)),
          (Series.bit seed.val n:ℝ)/2^(n+1)) ∧
    (∀ i, |2 + ∑ s ∈ Finset.range i, Regroup.block A s - c| ≤ (5/8:ℝ)/2^i) ∧
    HasSum (Regroup.block A) (c-2) ∧ Summable (fun i ↦ |Regroup.block A i|) := by
  have O := Regroup.old A (by simpa only [limit_eq_least hc] using hA)
  have N := Regroup.same Enclose.verified_residuals.narrow A
    (by simpa only [limit_eq_number hc] using hA)
  rw [← limit_eq_least hc] at O
  exact ⟨O.start,rfl,O.gap,fun i ↦ ⟨O.reviewed_integer i,N.1 i⟩,
    fun i ↦ ⟨rfl,O.reviewed_block i,N.2 i⟩,O.error,O.series,O.absolute⟩

/-- **Theorem S.3.** Individual numerators and signs. The rule `readAt` makes one
request with twelve guard bits at each index and returns `none` for an omission.
The sign at `n` is reported when the numerators at `n` and `n+1` are. At most one
of any four consecutive numerators is omitted, and at most two of any four signs. -/
theorem spacing (A : ℕ → ℝ) (hA : ∀ k, |A k - c| < (1/2:ℝ)^k) :
    (∀ n, Balanced.readAt A n = Balanced.inspect (2^n * A (n+12))) ∧
    (∀ n k, Balanced.readAt A n = some k → k = (Arithmetic.u n:ℤ)) ∧
    (∀ n k, Balanced.signed (Balanced.readAt A) n = some k → k = Arithmetic.delta n) ∧
    (∀ n, ((Finset.range 4).filter fun i ↦ Balanced.readAt A (n+i) = none).card ≤ 1) ∧
    (∀ n, ((Finset.range 4).filter fun i ↦
      Balanced.signed (Balanced.readAt A) (n+i) = none).card ≤ 2) := by
  have R := Balanced.unbounded (A := A) (by simpa only [limit_eq_least hc] using hA)
  exact ⟨fun _ ↦ rfl,fun n k ↦ R.entry n k trivial,fun n k ↦ R.digit n k trivial trivial,
    fun n ↦ R.four n fun _ _ ↦ trivial,fun n ↦ R.signs n fun _ _ ↦ trivial⟩

/-- One rational function supplies the approximations in the last two theorems. -/
theorem calculate (k : ℕ) : |(Rapid.Construct.calculate k:ℝ) - c| < (1/2:ℝ)^k := by
  rw [limit_eq hc]
  exact Rapid.Construct.calculate_error k

/-- Finite readings of the earlier series from two fixed rationals, in blocks
and individually. The second rational has error at most `4.14 * 10^(-75)`. -/
theorem readings :
    Regroup.Readout Regroup.midQ 135 ∧
    Arithmetic.u 135 = 67991915388261982330580679735393136622117 ∧
    Balanced.Reads (Balanced.readAt fun _ ↦ Regroup.midQ) (fun n ↦ n ≤ 129) ∧
    Regroup.Readout Rapid.amount 241 ∧
    Balanced.Reads (Balanced.readAt fun _ ↦ Rapid.amount) (fun n ↦ n ≤ 235) := by
  have E := data.enclosure.2.2.1
  have R := Rapid.amount_bits le_rfl
  rw [← limit_eq_number hc,limit_eq_least hc] at E
  rw [← limit_eq hc,limit_eq_least hc] at R
  have M := Regroup.middle E
  exact ⟨M.1,M.2,Balanced.fixed (Regroup.mid_precision E),Regroup.readout R,Balanced.fixed R⟩

/-- Seventy-three decimal places of `c` and `c^2`. -/
theorem decimals :
    1.5610178211032992034381358678503554035819193116616322848211588752847767704 < c ∧
    c < 1.5610178211032992034381358678503554035819193116616322848211588752847767704 + 1e-73 ∧
    2.4367766378020918359347398468983648734513196693862175510555666044646892105 < c^2 ∧
    c^2 < 2.4367766378020918359347398468983648734513196693862175510555666044646892105 + 1e-73 := by
  have E := Rapid.amount_error
  rw [← limit_eq hc,abs_le] at E
  have l : (1.561017821103299203438135867850355403581919311661632284821158875284776770478:ℝ) < c := by
    have := E.2
    norm_num [Rapid.amount] at this ⊢
    linarith
  have u : c < (1.561017821103299203438135867850355403581919311661632284821158875284776770488:ℝ) := by
    have := E.1
    norm_num [Rapid.amount] at this ⊢
    linarith
  have l₂ := pow_lt_pow_left₀ l (by norm_num) two_ne_zero
  have u₂ := pow_lt_pow_left₀ u (by linarith) two_ne_zero
  refine ⟨lt_trans (by norm_num) l,u.trans (by norm_num),lt_trans (by norm_num) l₂,
    u₂.trans (by norm_num)⟩

/-- **Proposition K.2.** The polynomial (3.5) on `[0,1]` already gives a feasible
measure after division by the indicated root. No integral equation is solved. -/
theorem quintic :
    (∀ x ≤ 1, Quintic.g x = model x) ∧ (∀ x, 1 < x → Quintic.g x = 0) ∧
    SparseRulers.Feasible
      (Profile.measure ((√0.999899)⁻¹ * 0.6266) ((√0.999899)⁻¹ • Quintic.g)) ∧
    c^2 ≤ 1/0.999899 * (243921007760329788419/156250000000000000000)^2 ∧ c^2 < 2.4373 := by
  have T : Profile.Trial 0.6266 Quintic.g :=
    ⟨by norm_num,Quintic.piece,fun x ↦ (Quintic.range_g x).1⟩
  have L (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0.999899 ≤ 0.6266 * Quintic.g t + phi Quintic.g t :=
    Quintic.coverage ht
  have cz : 0 ≤ (√0.999899)⁻¹ := by positivity
  have cf : (√0.999899)⁻¹^2 * 0.999899 = 1 := by
    rw [inv_pow,sq_sqrt (by norm_num),inv_mul_cancel₀ (by norm_num)]
  have U : Profile.Trial ((√0.999899)⁻¹ * 0.6266) ((√0.999899)⁻¹ • Quintic.g) :=
    ⟨mul_nonneg cz T.atom,T.piece.smul _,fun x ↦ mul_nonneg cz (T.nonneg x)⟩
  have e : erdos170.answer = c := tendsto_nhds_unique erdos170 hc
  obtain ⟨_,_,u,v⟩ := erdos170.quintic
  rw [e] at u v
  refine ⟨fun x hx ↦ Quintic.on_window hx,fun x hx ↦ Quintic.after hx,
    U.feasible fun t ht ↦ ?_,u.trans_eq (by ring),v⟩
  have key := mul_le_mul_of_nonneg_left (T.symm_level L t ht) (sq_nonneg (√0.999899)⁻¹)
  rw [cf] at key
  rw [Profile.Trial.phi_scale]
  simp only [Pi.smul_apply,smul_eq_mul]
  linarith only [key]

/-- **Proposition L.1**, the bound for finite rulers. -/
theorem finite_rulers (N : ℕ) : c * √((N:ℝ)+1) - 2/π < F N := by
  have e : (4:ℝ)/11 < 1/exp 1 :=
    (lt_div_iff₀ (exp_pos 1)).2 (by linarith only [exp_one_lt_d9.trans (by norm_num : _ < (11/4:ℝ))])
  have p : (7:ℝ)/11 < 2/π :=
    (lt_div_iff₀ pi_pos).2 (by linarith only [pi_lt_d6.trans (by norm_num : _ < (22/7:ℝ))])
  rw [limit_eq hc]
  linarith only [erdos170.strict_finite N,e,p]

end Erdos170.Article

#print axioms Erdos170.Article.candidate
#print axioms Erdos170.Article.system
#print axioms Erdos170.Article.main
#print axioms Erdos170.Article.reference
#print axioms Erdos170.Article.branch
#print axioms Erdos170.Article.feasible
#print axioms Erdos170.Article.minimum
#print axioms Erdos170.Article.evaluation
#print axioms Erdos170.Article.equation_series
#print axioms Erdos170.Article.regroup
#print axioms Erdos170.Article.spacing
#print axioms Erdos170.Article.calculate
#print axioms Erdos170.Article.readings
#print axioms Erdos170.Article.decimals
#print axioms Erdos170.Article.quintic
#print axioms Erdos170.Article.finite_rulers
