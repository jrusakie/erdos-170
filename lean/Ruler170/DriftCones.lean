module

public import Ruler170.TreeCoreRows

/-! Dos conos para cobrar el coste de trasladar el frente. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Localization.Drift
open SparseRulers Ruler170.Windows Ruler170.Reduction Ruler170.Harmonic

/-- La información sobre el extremo derecho que basta para ambas ventanas. -/
def Late (μ : Measure ℝ) : Prop :=
  (fold μ).real (Icc 0.20 1) ≤ 0.0003042

def mark (s : Set ℝ) (a x : ℝ) := s.indicator (fun _ ↦ a) x

def bill (p x : ℝ) :=
  mark (Ico 0 (0.14*p)) 0.277 x + mark (Ico 0 (0.32*p)) 0.322 x -
  mark (Icc (0.76*p) (1.24*p)) 0.054 x - mark (Icc (0.62*p) (1.38*p)) 0.087 x

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {p x : ℝ}

theorem bill_int (μ : Measure ℝ) [IsFiniteMeasure μ] (p : ℝ) :
    Integrable (bill p) (front μ) := by
  unfold bill mark
  exact ((((integrable_const _).indicator measurableSet_Ico).add
    ((integrable_const _).indicator measurableSet_Ico)).sub
    ((integrable_const _).indicator measurableSet_Icc)).sub
    ((integrable_const _).indicator measurableSet_Icc)

theorem paid (hf : Feasible μ) (fl : Late μ) (hp : 0.0017 ≤ p) (hu : p ≤ 0.05) :
    0 ≤ ∫ x, bill p x ∂front μ := by
  have bal {t a b l r : ℝ} (t0 : 0 < t) (t1 : t ≤ 0.05) (a0 : 0 ≤ a)
      (ab : a < b) (tb : t+b ≤ 0.8) (l0 : 0 < l) (r0 : 0 < r)
      (z : r * (t+b-a+0.0003042/2) ≤ l*t) :
      (front μ).real (Icc a b)*r ≤ (front μ).real (Ico 0 t)*l := by
    have e : (fold μ).real (Icc (1-t-b) 1) ≤ 0.0003042 :=
      (measureReal_mono (Icc_subset_Icc_left (by linarith only [tb]))).trans fl
    have i := (cones hf t0 (by linarith only [t1]) a0 ab (by linarith only [tb])
      e (div_nonneg r0.le l0.le)
      (by rw [div_mul_eq_mul_div,div_le_iff₀ l0]; linarith only [z])).1
    rw [div_mul_eq_mul_div,div_le_iff₀ l0] at i
    rw [front,measureReal_restrict_apply measurableSet_Ico,
      inter_eq_left.mpr (Ico_subset_Ico_right (by linarith only [t1])),
      measureReal_restrict_apply measurableSet_Icc]
    exact (mul_le_mul_of_nonneg_right (measureReal_mono inter_subset_left) r0.le).trans
      ((mul_comm _ _).le.trans i)
  have f := bal (t := 0.14*p) (a := 0.76*p) (b := 1.24*p) (l := 0.277) (r := 0.054)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num)
    (by norm_num) (by linarith)
  have g := bal (t := 0.32*p) (a := 0.62*p) (b := 1.38*p) (l := 0.322) (r := 0.087)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num)
    (by norm_num) (by linarith)
  have j (s : Set ℝ) (a : ℝ) (hs : MeasurableSet s) :
      Integrable (mark s a) (front μ) := (integrable_const _).indicator hs
  have a := j (Ico 0 (0.14*p)) 0.277 measurableSet_Ico
  have b := j (Ico 0 (0.32*p)) 0.322 measurableSet_Ico
  have c := j (Icc (0.76*p) (1.24*p)) 0.054 measurableSet_Icc
  have d := j (Icc (0.62*p) (1.38*p)) 0.087 measurableSet_Icc
  unfold bill
  have ab : Integrable (fun x ↦ mark (Ico 0 (0.14*p)) 0.277 x +
    mark (Ico 0 (0.32*p)) 0.322 x) (front μ) := a.add b
  rw [integral_sub (ab.sub' c) d,integral_sub ab c,integral_add a b]
  simp only [mark,integral_indicator_const _ measurableSet_Ico,
    integral_indicator_const _ measurableSet_Icc,smul_eq_mul]
  linarith only [f,g]

theorem near_cost (hp : 0 < p) (hx : 0 ≤ x) :
    (0.14 + bill p x)*p^2 ≤ (x-p)^2 := by
  have n := sq_nonneg p
  have left {a : ℝ} (h : x ≤ p-a*p) (a0 : 0 ≤ a) : (a*p)^2 ≤ (x-p)^2 := by
    rw [← neg_sq (x-p),neg_sub]
    exact pow_le_pow_left₀ (mul_nonneg a0 hp.le) (by linarith only [h]) 2
  have out {a : ℝ} (h : x ≤ p-a*p ∨ p+a*p ≤ x) (a0 : 0 ≤ a) : (a*p)^2 ≤ (x-p)^2 := by
    rcases h with l|r
    · exact left l a0
    exact pow_le_pow_left₀ (mul_nonneg a0 hp.le) (by linarith only [r]) 2
  unfold bill mark
  by_cases a : x < 0.14*p
  · rw [indicator_of_mem (show x ∈ Ico 0 (0.14*p) from ⟨hx,a⟩),
        indicator_of_mem (show x ∈ Ico 0 (0.32*p) from ⟨hx,by linarith⟩),
        indicator_of_notMem (show x ∉ Icc (0.76*p) (1.24*p) from fun e ↦ by linarith [e.1]),
        indicator_of_notMem (show x ∉ Icc (0.62*p) (1.38*p) from fun e ↦ by linarith [e.1])]
    linarith only [n,left (a := 0.86) (by linarith) (by norm_num)]
  rw [indicator_of_notMem (show x ∉ Ico 0 (0.14*p) from fun e ↦ a e.2)]
  by_cases b : x < 0.32*p
  · rw [indicator_of_mem (show x ∈ Ico 0 (0.32*p) from ⟨hx,b⟩),
        indicator_of_notMem (show x ∉ Icc (0.76*p) (1.24*p) from fun e ↦ by linarith [e.1]),
        indicator_of_notMem (show x ∉ Icc (0.62*p) (1.38*p) from fun e ↦ by linarith [e.1])]
    linarith only [n,left (a := 0.68) (by linarith) (by norm_num)]
  rw [indicator_of_notMem (show x ∉ Ico 0 (0.32*p) from fun e ↦ b e.2)]
  by_cases c : x ∈ Icc (0.76*p) (1.24*p)
  · rw [indicator_of_mem c,indicator_of_mem
      (show x ∈ Icc (0.62*p) (1.38*p) from ⟨by linarith [c.1],by linarith [c.2]⟩)]
    linarith only [n,sq_nonneg (x-p)]
  rw [indicator_of_notMem c]
  by_cases d : x ∈ Icc (0.62*p) (1.38*p)
  · rw [indicator_of_mem d]
    have h : x ≤ p-0.24*p ∨ p+0.24*p ≤ x := by
      by_contra! h
      exact c ⟨by linarith [h.1],by linarith [h.2]⟩
    linarith only [n,out h (by norm_num)]
  rw [indicator_of_notMem d]
  have h : x ≤ p-0.38*p ∨ p+0.38*p ≤ x := by
    by_contra! h
    exact d ⟨by linarith [h.1],by linarith [h.2]⟩
  linarith only [n,out h (by norm_num)]

theorem far_cost (hp : 0 ≤ p) (hx : p ≤ x) : bill p x ≤ 0 := by
  unfold bill mark
  rw [indicator_of_notMem (show x ∉ Ico 0 (0.14*p) from fun e ↦ by linarith [e.2]),
      indicator_of_notMem (show x ∉ Ico 0 (0.32*p) from fun e ↦ by linarith [e.2])]
  exact sub_nonpos.mpr (le_trans (sub_nonpos.mpr (by rw [add_zero]
                                                     exact indicator_nonneg (fun _ _ ↦ by norm_num) _))
    (indicator_nonneg (fun _ _ ↦ by norm_num) _))

end Ruler170.Localization.Drift
open Ruler170.Localization.Drift
#check @paid
#check @near_cost
#print axioms paid
#print axioms near_cost
#print axioms far_cost
