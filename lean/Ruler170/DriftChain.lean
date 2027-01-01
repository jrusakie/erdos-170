module

public import Ruler170.DriftSpill
public import Ruler170.FourierCone

/-! Transferencia entre dos recortes de la parábola mediante un cono del extremo. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Localization.Drift
open SparseRulers Ruler170.Windows Ruler170.Reduction Ruler170.Harmonic

/-- Se paga el nuevo suelo bajando el techo de la parábola.
La corrección integrada no es positiva a la derecha del centro. -/
def Chain (μ : Measure ℝ) (p l r : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, Integrable f (front μ) ∧ 0 ≤ ∫ x, f x ∂front μ ∧
    (∀ x, p ≤ x → f x ≤ 0) ∧
    ∀ x, 0 ≤ x → min ((x-p)^2) (l*p^2) + max (r*p^2-(x-p)^2) 0 + f x ≤ (x-p)^2

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {p l r l' r' t w x : ℝ}

omit [IsFiniteMeasure μ] in
theorem Chain.start (μ : Measure ℝ) (p l : ℝ) : Chain μ p l 0 := by
  refine ⟨fun _ ↦ 0,integrable_zero _ ℝ (front μ),by simp,fun _ _ ↦ le_rfl,fun x _ ↦ ?_⟩
  rw [zero_mul,zero_sub,max_eq_right (neg_nonpos.mpr (sq_nonneg _)),add_zero,add_zero]
  exact min_le_left _ _

structure Step (l r l' r' t w : ℝ) : Prop where
  tp : 0 < t
  th : t ≤ 1
  wp : 0 < w
  wh : w ≤ 1
  lc : l' < l
  rc : r < r'
  top : l ≤ (1-t)^2
  floor : r' ≤ w^2
  price : (r'-r)*(t+2*w+0.56) ≤ (l-l')*t

variable (d : Step l r l' r' t w)
include d

theorem Step.top_cut (hp : 0 ≤ p) :
    min ((x-p)^2) (l'*p^2) + mark (Ico 0 (t*p)) (l-l') x * p^2 ≤
      min ((x-p)^2) (l*p^2) := by
  unfold mark
  by_cases a : x ∈ Ico 0 (t*p)
  · rw [indicator_of_mem a]
    have z : l*p^2 ≤ (x-p)^2 := by
      have g := mul_le_mul_of_nonneg_right d.top (sq_nonneg p)
      rw [← mul_pow] at g
      rw [← neg_sq (x-p)]
      exact g.trans (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr d.th) hp)
        (by linarith only [a.2]) 2)
    rw [min_eq_right z]
    linarith only [min_le_right ((x-p)^2) (l'*p^2)]
  rw [indicator_of_notMem a,zero_mul,add_zero]
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_right d.lc.le (sq_nonneg p))

theorem Step.bottom_cut (hp : 0 ≤ p) :
    max (r'*p^2-(x-p)^2) 0 - mark (Icc (p-w*p) (p+w*p)) (r'-r) x * p^2 ≤
      max (r*p^2-(x-p)^2) 0 := by
  unfold mark
  have g := mul_le_mul_of_nonneg_right d.rc.le (sq_nonneg p)
  by_cases a : x ∈ Icc (p-w*p) (p+w*p)
  · rw [indicator_of_mem a]
    apply _root_.sub_le_iff_le_add.mpr
    apply max_le
    · linarith only [le_max_left (r*p^2-(x-p)^2) 0]
    linarith only [g,le_max_right (r*p^2-(x-p)^2) 0]
  have z : r'*p^2 ≤ (x-p)^2 := by
    have e := mul_le_mul_of_nonneg_right d.floor (sq_nonneg p)
    rw [← mul_pow] at e
    have h : w*p ≤ |x-p| := by
      by_contra! h
      exact a ⟨by linarith only [(abs_lt.mp h).1],by linarith only [(abs_lt.mp h).2]⟩
    exact e.trans ((pow_le_pow_left₀ (mul_nonneg d.wp.le hp) h 2).trans_eq (sq_abs _))
  rw [indicator_of_notMem a,zero_mul,sub_zero,max_eq_right (sub_nonpos.mpr z)]
  exact le_max_right _ _

theorem Step.paid (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    (hp : 0.0017 ≤ p) (hu : p ≤ 0.05) :
    (front μ).real (Icc (p-w*p) (p+w*p))*(r'-r) ≤ (front μ).real (Ico 0 (t*p))*(l-l') := by
  have p0 : 0 < p := by linarith only [hp]
  have tp := mul_pos d.tp p0
  have wp := mul_pos d.wp p0
  have th := mul_le_of_le_one_left p0.le d.th
  have wh := mul_le_of_le_one_left p0.le d.wh
  have h : (fold μ).real (Icc (1-t*p-(p+w*p)) 1) ≤ 0.0019 :=
    (measureReal_mono (Icc_subset_Icc_left (by linarith only [th,wh,hu]))).trans
      (Laplace.Secants.tail_charge hf hc)
  have L := sub_pos.mpr d.lc
  have R := sub_pos.mpr d.rc
  have c := (cones hf tp (by linarith only [th,hu]) (sub_nonneg.mpr wh)
    (by linarith only [wp]) (by linarith only [wh,th,hu]) h (div_nonneg R.le L.le)
    (by
      rw [div_mul_eq_mul_div,div_le_iff₀ L]
      linarith only [mul_le_mul_of_nonneg_right d.price p0.le,
        mul_le_mul_of_nonneg_left (show 0.0019/2 ≤ 0.56*p by linarith only [hp]) R.le])).1
  rw [div_mul_eq_mul_div,div_le_iff₀ L] at c
  rw [front,measureReal_restrict_apply measurableSet_Ico,
    inter_eq_left.mpr (Ico_subset_Ico_right (by linarith only [th,hu])),
    measureReal_restrict_apply measurableSet_Icc]
  exact (mul_le_mul_of_nonneg_right (measureReal_mono inter_subset_left) R.le).trans
    ((mul_comm _ _).le.trans c)

theorem Step.next (h : Chain μ p l r) (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) (hp : 0.0017 ≤ p) (hu : p ≤ 0.05) :
    Chain μ p l' r' := by
  obtain ⟨f,i,j,m,n⟩ := h
  let a := mark (Ico 0 (t*p)) (l-l')
  let b := mark (Icc (p-w*p) (p+w*p)) (r'-r)
  have ia : Integrable a (front μ) := (integrable_const _).indicator measurableSet_Ico
  have ib : Integrable b (front μ) := (integrable_const _).indicator measurableSet_Icc
  have p0 : 0 ≤ p := by linarith only [hp]
  refine ⟨fun x ↦ f x + (a x-b x)*p^2,i.add ((ia.sub ib).mul_const _),?_,?_,?_⟩
  · have ab : Integrable (fun x ↦ a x - b x) (front μ) := ia.sub ib
    rw [integral_add i (ab.mul_const _),integral_mul_const,integral_sub ia ib]
    apply add_nonneg j
    apply mul_nonneg _ (sq_nonneg p)
    unfold a b mark
    rw [integral_indicator_const _ measurableSet_Ico,integral_indicator_const _ measurableSet_Icc,
      smul_eq_mul,smul_eq_mul]
    exact sub_nonneg.mpr (d.paid hf hc hp hu)
  · intro x hx
    apply add_nonpos (m x hx)
    apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have k : a x = 0 := indicator_of_notMem
      (show x ∉ Ico 0 (t*p) from fun e ↦ e.2.not_ge ((mul_le_of_le_one_left p0 d.th).trans hx)) _
    rw [k,zero_sub]
    exact neg_nonpos.mpr (indicator_nonneg (fun _ _ ↦ sub_nonneg.mpr d.rc.le) _)
  intro x hx
  unfold a b
  linarith only [n x hx,d.top_cut (x := x) p0,d.bottom_cut (x := x) p0]

end Ruler170.Localization.Drift
open Ruler170.Localization.Drift
#check @Step.next
#print axioms Step.next
