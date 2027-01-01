module

public import Ruler170.Assembly
public import Ruler170.Rigidity

/-!
# Reduction from local estimates to a global bound and its equality case

The profile and the estimates in this file are hypotheses of the reduction.
They are obtained in the paper. Neither occurs as a hypothesis of the
unconditional series and minimum theorems.
-/
@[expose] public section
noncomputable section
open MeasureTheory Measure Filter Set
open scoped ENNReal

namespace Ruler170.Reduction
open SparseRulers
variable {μ : Measure ℝ} [IsFiniteMeasure μ]

def reflect (μ : Measure ℝ) : Measure ℝ := μ.map fun x => 1-x

instance reflect_finite : IsFiniteMeasure (reflect μ) := by
  unfold reflect
  infer_instance

theorem involution (μ : Measure ℝ) : reflect (reflect μ) = μ := by
  unfold reflect
  rw [map_map (by fun_prop) (by fun_prop)]
  simp

theorem mass_reflect (μ : Measure ℝ) :
    (reflect μ).real (Icc 0 1) = μ.real (Icc 0 1) := by
  rw [reflect, measureReal_def, map_apply (by fun_prop) measurableSet_Icc]
  have pre : (fun x : ℝ => 1-x) ⁻¹' Icc 0 1 = Icc 0 1 := by
    ext x
    simp only [mem_preimage,mem_Icc]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  rw [pre,measureReal_def]

theorem reflect_feasible (hμ : Feasible μ) : Feasible (reflect μ) := by
  constructor
  · rw [reflect, map_apply (by fun_prop) measurableSet_Icc.compl]
    apply measure_mono_null _ hμ.1
    intro x hx h
    apply hx
    exact ⟨by linarith [h.2],by linarith [h.1]⟩
  rw [← Endpoint.difference_map]
  have f : Measurable (fun x : ℝ => 1-x) := by fun_prop
  have g : Measurable (fun z : ℝ × ℝ => z.1-z.2) := by fun_prop
  have eq : (fun z : ℝ × ℝ => z.1-z.2) ∘
      Prod.map (fun x : ℝ => 1-x) (fun x : ℝ => 1-x) =
      (fun z : ℝ × ℝ => z.1-z.2) ∘ Prod.swap := by
    funext z
    simp only [Function.comp_apply,Prod.map_fst,Prod.map_snd,Prod.fst_swap,Prod.snd_swap]
    ring
  rw [reflect,map_prod_map μ μ f f,map_map g (by fun_prop),eq,
    ← map_map g measurable_swap,prod_swap, Endpoint.difference_map]
  exact hμ.2

def initial (μ : Measure ℝ) := μ.real (Ico 0 (1/20))

def centre (μ : Measure ℝ) :=
  (∫ x in Ico (0:ℝ) (1/20), x ∂μ) / initial μ

def variance (μ : Measure ℝ) :=
  (∫ x in Ico (0:ℝ) (1/20), (x-centre μ)^2 ∂μ) / initial μ

/-- Zero variance forces the entire initial cluster to be at zero, even
when a competitor has no density. The interval is half open. -/
theorem point_cluster (hμ : Feasible μ) (ha : 0 < initial μ) (hv : variance μ = 0) :
    ∀ᵐ x ∂μ.restrict (Ico 0 (1/20)), x = (0:ℝ) := by
  let c := centre μ
  have hf : Continuous (fun x : ℝ => (x-c)^2) := by fun_prop
  have int : IntegrableOn (fun x : ℝ => (x-c)^2) (Ico 0 (1/20)) μ :=
    (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have zero : ∫ x in Ico 0 (1/20), (x-c)^2 ∂μ = 0 :=
    (div_eq_zero_iff.mp hv).resolve_right ha.ne'
  have ae : ∀ᵐ x ∂μ.restrict (Ico 0 (1/20)), x = c := by
    have e := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) int).mp zero
    filter_upwards [e] with x hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  by_cases hc : c = 0
  · simpa only [hc] using ae
  let r := min |c| (1/20)
  have hr : 0 < r := lt_min (abs_pos.mpr hc) (by norm_num)
  have small : r ≤ 1/20 := min_le_right _ _
  have none : μ (Ico 0 r) = 0 := by
    rw [← compl_compl (Ico 0 r), ← mem_ae_iff]
    have ae' := (ae_restrict_iff' measurableSet_Ico).1 ae
    filter_upwards [ae'] with x hx
    intro hx'
    have h := hx ⟨hx'.1,hx'.2.trans_le small⟩
    have e : x < |c| := hx'.2.trans_le (min_le_left _ _)
    rw [← h,abs_of_nonneg hx'.1] at e
    exact e.false
  have empty : μ.real (Ico 0 r) = 0 := by simp [measureReal_def,none]
  exact (hr.ne' (Endpoint.no_initial_gap hμ hr.le (by linarith) empty)).elim

/-- Gap mass of the difference of the initial and remaining clusters. -/
def gap (μ : Measure ℝ) (b : ℝ) : ℝ :=
  ((μ.restrict (Ico 0 (1/20))).prod (μ.restrict (Icc (1/20) 1))).real
    {z | z.2 - z.1 ∈ Ioo 0 b} / initial μ

/-- The inputs supplied by localization and the dual proof in the paper.
Here w, m, v, γ and α are fixed by the measure and the proposed profile.
The last estimate concerns the unsmoothed case only. The symbols q, x,
y and z denote the squared norm, two projection squares and excess mass. -/
def Estimates (a b : ℝ) (h : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  let w := μ.real (Icc 0 1)
  let m := a + ∫ t, h t
  let v := variance μ
  let γ := gap μ b
  let α := initial μ + γ - a
  0.621922 ≤ initial μ ∧ γ ≤ 0.004416 ∧
  ∃ s C q x y B G E z : ℝ, Assembly.row v α s C ∧ 0 ≤ q ∧ 0 ≤ x ∧
    B+G+E+z^2/(2*m) ≤ (w-m)+(w-m)^2/(2*m) ∧
    s+(0.041-0.0158)*q+x+0.25*y ≤ B ∧
    -5.70*C*v-(0.010+γ)*q-0.5*x-0.20*y ≤ G ∧
    -(0.00894+0.00107)*q-0.3*x-0.05*y ≤ E ∧
    ((∀ᵐ t ∂μ.restrict (Ico 0 (1/20)), t = (0:ℝ)) → v = 0 →
      ∀ S : Set ℝ, MeasurableSet S → S ⊆ Icc b 1 →
        |μ.real S - (Profile.measure a h).real S| ≤ 3*|α|+5*√q+|z|)

/-- Conversion of the three error terms into a squared discrepancy. -/
theorem square_control {m α q z D : ℝ} (hm : 0 < m) (hm' : m ≤ 2) (hq : 0 ≤ q)
    (h : |D| ≤ 3*|α|+5*√q+|z|) :
    D^2 ≤ 33000*(1.906*α^2+0.000774*q+z^2/(2*m)) := by
  let a := 3*|α|+|z|
  have e : (a+5*√q)^2 ≤ 51*a^2 + 25.5*q := by
    have e := sq_nonneg (10*a - √q)
    linarith only [e, Real.sq_sqrt hq]
  have f : a^2 ≤ 18*α^2 + 2*z^2 := by
    dsimp only [a]
    linarith only [sq_nonneg (3*|α|-|z|),sq_abs α,sq_abs z]
  have g : z^2/4 ≤ z^2/(2*m) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have he : |D| ≤ a+5*√q := by dsimp [a]; linarith only [h]
  have hd := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hd
  linarith only [hd,e,f,g,hq,sq_nonneg α,sq_nonneg z]

/-- A bound for the actual initial variance, and at zero variance a
bound for all discrepancies on the terminal part of the interval. -/
def Stability (a b : ℝ) (h : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  let w := μ.real (Icc 0 1)
  let m := a + ∫ t, h t
  let D := (w-m)+(w-m)^2/(2*m)
  0.20735*variance μ ≤ D ∧ (variance μ = 0 →
    ∀ S : Set ℝ, MeasurableSet S → S ⊆ Icc b 1 →
      (μ.real S - (Profile.measure a h).real S)^2 ≤ 33000*D)

variable {a b : ℝ} {h : ℝ → ℝ}

theorem mass_pos (p : Profile a b h) : 0 < a + ∫ t, h t :=
  add_pos_of_pos_of_nonneg p.atom (integral_nonneg p.nonneg)

/-- No numerical information beyond the displayed hypotheses is imported. -/
theorem estimates_imply_stability (p : Profile a b h) (hm' : a + (∫ t, h t) ≤ 2)
    (hμ : Feasible μ) (H : Estimates a b h μ) : Stability a b h μ := by
  obtain ⟨hl,hg,s,C,q,x,y,B,G,E,z,hr,hq,hx,dual,hc,hg',he,tail⟩ := H
  have lower := Assembly.reserve hr hg hq hc hg' he
  have pos := mass_pos p
  have bound := (add_le_add_left lower _).trans dual
  have nz : 0 ≤ z^2/(2*(a + ∫ t, h t)) := by positivity
  unfold Stability
  dsimp only
  constructor
  · split_ifs at bound <;> linarith [sq_nonneg (initial μ + gap μ b - a)]
  intro hv S hs sub
  have pt := point_cluster hμ (by linarith only [hl]) hv
  have e := square_control pos hm' hq (tail pt hv S hs sub)
  rw [ite_eq_left hv, hv] at bound
  linarith only [e,bound,hx]

/-- Local comparison and equality, for actual measures. -/
theorem local_conclusion (p : Profile a b h) (hm' : a + (∫ t, h t) ≤ 2)
    (hμ : Feasible μ) (H : Estimates a b h μ) :
    a + (∫ t, h t) ≤ μ.real (Icc 0 1) ∧
    (μ.real (Icc 0 1) = a + (∫ t, h t) → μ = Profile.measure a h) := by
  have st := estimates_imply_stability p hm' hμ H
  obtain ⟨_,hg,s,C,q,x,y,B,G,E,z,hr,hq,hx,dual,hc,hg',he,_⟩ := H
  have res := Assembly.from_estimates (mass_pos p) measureReal_nonneg hr hg hq hx dual hc hg' he
  refine ⟨res.1,fun eq => ?_⟩
  have := p.finite
  apply p.tail_rigidity hμ _ eq.le
  ext S hS
  rw [restrict_apply hS,restrict_apply hS]
  have diff := st.2 (res.2 eq).1 (S ∩ Icc b 1) (hS.inter measurableSet_Icc) inter_subset_right
  rw [eq,sub_self] at diff
  simp only [zero_pow (by decide : 2 ≠ 0),zero_div,add_zero,mul_zero] at diff
  have d := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm diff (sq_nonneg _)))
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top (Profile.measure a h) _)).mp d

/-- The outstanding analytic input for a fixed choice of profile.
It is enough to produce local estimates below a rational squared-mass
cutoff and in just one orientation for each measure. -/
def Localized (a b : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ μ : Measure ℝ, IsFiniteMeasure μ → Feasible μ → (μ.real (Icc 0 1))^2 ≤ 2.43677664 →
    Estimates a b h μ ∨ Estimates a b h (reflect μ)

/-- The cutoff and change of orientation require no further estimates. -/
theorem global_conclusion (p : Profile a b h)
    (hu : a + (∫ t, h t) ≤ 1.56101782110330) (localised : Localized a b h)
    (hμ : Feasible μ) :
    a + (∫ t, h t) ≤ μ.real (Icc 0 1) ∧
    (μ.real (Icc 0 1) = a + (∫ t, h t) ↔
      μ = Profile.measure a h ∨ μ = reflect (Profile.measure a h)) := by
  have hm' : a + (∫ t, h t) ≤ 2 := hu.trans (by norm_num)
  suffices core : a + (∫ t, h t) ≤ μ.real (Icc 0 1) ∧
      (μ.real (Icc 0 1) = a + (∫ t, h t) →
       μ = Profile.measure a h ∨ μ = reflect (Profile.measure a h)) by
    refine ⟨core.1,core.2,?_⟩
    rintro (eq|eq)
    · rw [eq,p.mass]
    rw [eq,mass_reflect,p.mass]
  by_cases small : (μ.real (Icc 0 1))^2 ≤ 2.43677664
  · rcases localised μ inferInstance hμ small with direct|reverse
    · obtain ⟨lo,eq⟩ := local_conclusion p hm' hμ direct
      exact ⟨lo,fun e => Or.inl (eq e)⟩
    have H := local_conclusion p hm' (reflect_feasible hμ) reverse
    rw [mass_reflect] at H
    refine ⟨H.1,fun e => Or.inr ?_⟩
    rw [← H.2 e,involution]
  have lt := Assembly.above_cutoff (mass_pos p) hu measureReal_nonneg (lt_of_not_ge small)
  exact ⟨lt.le,fun e => (lt.ne' e).elim⟩

end Ruler170.Reduction
end
