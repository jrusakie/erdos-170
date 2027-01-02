module

public import Ruler170.DriftChain

/-! Diez conos pagados por el corte de masa, con el mismo coste de la media. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Localization.Drift
open SparseRulers Ruler170.Windows Ruler170.Reduction Ruler170.Harmonic

namespace Ten
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {p y : ℝ}
    (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
include hf hc

theorem certificate (hp : 0.0017 ≤ p) (hu : p ≤ 0.05) : Chain μ p 0.14 0.14 := by
  have a0 := Chain.start μ p 0.9025
  have a1 := (show Step 0.9025 0 0.81 0.0059 0.05 0.077 by constructor <;> norm_num).next
    a0 hf hc hp hu
  have a2 := (show Step 0.81 0.0059 0.7225 0.01528 0.1 0.124 by constructor <;> norm_num).next
    a1 hf hc hp hu
  have a3 := (show Step 0.7225 0.01528 0.64 0.02687 0.15 0.164 by constructor <;> norm_num).next
    a2 hf hc hp hu
  have a4 := (show Step 0.64 0.02687 0.5476 0.0422 0.2 0.206 by constructor <;> norm_num).next
    a3 hf hc hp hu
  have a5 := (show Step 0.5476 0.0422 0.4624 0.0587 0.26 0.243 by constructor <;> norm_num).next
    a4 hf hc hp hu
  have a6 := (show Step 0.4624 0.0587 0.3844 0.07565 0.32 0.276 by constructor <;> norm_num).next
    a5 hf hc hp hu
  have a7 := (show Step 0.3844 0.07565 0.3136 0.09252 0.38 0.305 by constructor <;> norm_num).next
    a6 hf hc hp hu
  have a8 := (show Step 0.3136 0.09252 0.25 0.10889 0.44 0.33 by constructor <;> norm_num).next
    a7 hf hc hp hu
  have a9 := (show Step 0.25 0.10889 0.1936 0.1244 0.5 0.353 by constructor <;> norm_num).next
    a8 hf hc hp hu
  have a10 := (show Step 0.1936 0.1244 0.14 0.14 0.56 0.375 by constructor <;> norm_num).next
    a9 hf hc hp hu
  exact a10

theorem correction (hp : 0.0017 ≤ p) (hu : p ≤ 0.05) (e : p ≤ y) :
    ∃ f : ℝ → ℝ, Integrable f (front μ) ∧ 0 ≤ ∫ x, f x ∂front μ ∧ ∀ x, 0 ≤ x →
      0.14*p^2 + mark (Ici y) ((y-p)^2-0.14*p^2) x + f x ≤ (x-p)^2 := by
  obtain ⟨f,i,j,m,n⟩ := certificate hf hc hp hu
  refine ⟨f,i,j,fun x hx ↦ ?_⟩
  unfold mark
  by_cases a : x ∈ Ici y
  · rw [indicator_of_mem a]
    have b := pow_le_pow_left₀ (sub_nonneg.mpr e) (show y-p ≤ x-p by linarith only [show y ≤ x from a]) 2
    linarith only [b,m x (e.trans a)]
  rw [indicator_of_notMem a,add_zero]
  have z := n x hx
  rcases le_total ((x-p)^2) (0.14*p^2) with l|l
  · rw [min_eq_left l,max_eq_left (sub_nonneg.mpr l)] at z
    linarith only [z]
  rw [min_eq_right l,max_eq_right (sub_nonpos.mpr l),add_zero] at z
  exact z

theorem moment (h : 0 < initial μ)
    (hp : 0.0017 ≤ p) (hu : p ≤ 0.05) (e : p ≤ y) :
    0.14*p^2 + probability μ y * ((y-p)^2-0.14*p^2) ≤ second μ p / initial μ := by
  let c := (y-p)^2-0.14*p^2
  have m : Integrable (mark (Ici y) c) (front μ) :=
    (integrable_const _).indicator measurableSet_Ici
  have k : Integrable (fun x ↦ 0.14*p^2 + mark (Ici y) c x) (front μ) :=
    (integrable_const _).add m
  obtain ⟨f,b,t,cost⟩ := correction hf hc hp hu e
  have fs : ∀ᵐ x ∂front μ, x ∈ Ico (0:ℝ) (1/20) := ae_restrict_mem measurableSet_Ico
  have z : (∫ x, 0.14*p^2 + mark (Ici y) c x + f x ∂front μ) ≤ second μ p :=
    integral_mono_ae (k.add b) (second_int μ p) <|
      fs.mono fun _ hx ↦ cost _ hx.1
  rw [integral_add k b,integral_add (integrable_const _) m,integral_const,smul_eq_mul,
    front_mass] at z
  have mk : (∫ x, mark (Ici y) c x ∂front μ) = Windows.count μ y * c :=
    integral_indicator_const _ measurableSet_Ici
  rw [mk] at z
  rw [probability,div_mul_eq_mul_div,le_div_iff₀ h,add_mul,div_mul_cancel₀ _ h.ne']
  dsimp [c] at z
  linarith only [z,t]

theorem mean_cost (h : 0 < initial μ)
    (hp : 0.0017 ≤ centre μ) : 0.14*(centre μ)^2 ≤ variance μ := by
  have i := centre_cap h
  have z := moment hf hc h hp i (y := 1) (by linarith)
  have a : 0 ≤ probability μ 1 := div_nonneg measureReal_nonneg h.le
  have b : 0 ≤ (1-centre μ)^2-0.14*(centre μ)^2 := by
    linarith only [sq_nonneg (centre μ),i]
  exact (le_add_of_nonneg_right (mul_nonneg a b)).trans z

theorem mean_limit (h : 0 < initial μ)
    (v : variance μ ≤ 0.00001622) : centre μ < 0.01077 := by
  by_contra! p
  have c := mean_cost hf hc h (by linarith only [p])
  linarith only [v,c,pow_le_pow_left₀ (by norm_num) p 2]

variable (h : 0 < initial μ) (v : variance μ ≤ 0.00001622)
include h v

theorem uniform {δ y : ℝ} (hy : 0.01077 ≤ y) (hd : 0 ≤ δ)
    (s : δ ≤ (y-0.0017)^2) (a : 0.0000163*y^2 ≤ (0.86*0.0000163+0.14*δ)*(y^2-δ)) :
    probability μ y * δ ≤ variance μ := by
  have q : 0 ≤ probability μ y := div_nonneg measureReal_nonneg h.le
  rcases le_total (centre μ) 0.0017 with p|p
  · have e : centre μ < y := by linarith only [p,hy]
    refine le_trans (mul_le_mul_of_nonneg_left (s.trans ?_) q)
      ((le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr e))).mp (Windows.tail h e))
    exact pow_le_pow_left₀ (by linarith only [hy]) (by linarith only [p]) 2
  have k := (mean_limit hf hc h v).le.trans hy
  exact remove_centre v q (mean_cost hf hc h p) (moment hf hc h p (centre_cap h) k) hd a

theorem three : probability μ 0.03 * 0.00078 ≤ variance μ :=
  uniform hf hc h v (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem eighteen : probability μ (0.18-edge) ≤ 3750 * variance μ := by
  have a := uniform hf hc h v (δ := 1/3750) (y := 0.18-edge)
    (by norm_num [edge]) (by norm_num) (by norm_num [edge]) (by norm_num [edge])
  linarith only [a]

theorem twenty : probability μ (0.20-edge) ≤ 690 * variance μ := by
  have a := uniform hf hc h v (δ := 1/690) (y := 0.20-edge)
    (by norm_num [edge]) (by norm_num) (by norm_num [edge]) (by norm_num [edge])
  linarith only [a]

theorem short (g : μ.real (Icc 0.05 0.18) ≤ 0.004416) :
    (Ruler170.Dual.cross μ).real (Ioo 0 0.02) / initial μ ≤ 5.70 * variance μ := by
  have a : μ.real (Icc 0.05 0.07) ≤ 0.004416 :=
    (measureReal_mono (Icc_subset_Icc_right (by norm_num))).trans g
  have c := mul_le_mul_of_nonneg_left a
    (show 0 ≤ probability μ 0.03 from div_nonneg measureReal_nonneg h.le)
  unfold probability at c
  rw [div_mul_eq_mul_div] at c
  have e := (div_le_div_of_nonneg_right (Rates.short_cross μ) h.le).trans c
  have z := three hf hc h v
  unfold probability at z
  linarith only [z,e,variance_nonneg μ]

end Ten

end Ruler170.Localization.Drift
open Ruler170.Localization.Drift
#check @Ten.certificate
#check @Ten.moment
#check @Ten.short
#print axioms Ten.moment
#print axioms Ten.short
#print axioms Ten.eighteen
#print axioms Ten.twenty
