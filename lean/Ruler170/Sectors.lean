module

public import Ruler170.Polar
public import Ruler170.Balance

/-! # The affine and angular rows of a localization certificate -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Harmonic
open SparseRulers

def scale (l h : ℝ) := 1/(√l+√h)
def center (l h : ℝ) := scale l h*√(l*h)
def sector (μ : Measure ℝ) (t θ D : ℝ) := ∃ φ, phase μ t φ ∧ |φ-θ| ≤ D

variable {l h t D θ : ℝ} {μ : Measure ℝ}

theorem secant {x : ℝ} (p : 0 ≤ l) (q : 0 < h) (e : x ∈ Icc l h) :
    center l h + scale l h*x ≤ √x := by
  have E := mul_nonneg (sub_nonneg.mpr (sqrt_le_sqrt e.1)) (sub_nonneg.mpr (sqrt_le_sqrt e.2))
  unfold center scale
  rw [← mul_add,sqrt_mul p,one_div,inv_mul_le_iff₀ (by positivity)]
  linarith only [E,sq_sqrt (p.trans e.1)]

theorem sector_lines (p : 0 ≤ l) (q : 0 < h) (e : power μ t ∈ Icc l h)
    (a : sector μ t θ D) (b : D ≤ π/2) :
    cos D * (center l h + scale l h * power μ t) ≤ project μ t θ ∧
    0 ≤ sin D * project μ t θ + cos D * normal μ t θ ∧
    0 ≤ sin D * project μ t θ - cos D * normal μ t θ := by
  obtain ⟨φ,H,s⟩ := a
  obtain ⟨A,B⟩ := projection H θ
  rw [A,B]
  have z := (abs_nonneg _).trans s
  have c := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith only [z,pi_pos]) b
  have G := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (b.trans (half_le_self pi_pos.le)) s
  rw [cos_abs] at G
  have v := sqrt_nonneg (power μ t)
  obtain ⟨d,u⟩ := abs_le.mp s
  refine ⟨(mul_le_mul_of_nonneg_left (secant p q e) c).trans ?_,?_,?_⟩
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left G v
  · have S := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ D+(φ-θ) by linarith) (by linarith)
    rw [sin_add] at S
    linarith only [mul_nonneg v S]
  · have S := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ D-(φ-θ) by linarith) (by linarith)
    rw [sin_sub] at S
    linarith only [mul_nonneg v S]

variable [IsFiniteMeasure μ]

theorem mass_lines (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) :
    2+1.56027794204*1.5610178219 ≤
      (1.56027794204+1.5610178219)*μ.real univ-(fold μ).real univ ∧
    -(0.43677664:ℝ) ≤ -(fold μ).real univ ∧
    ∀ q : ℝ, -2-q^2 ≤ 2*q*μ.real univ+(fold μ).real univ := by
  obtain ⟨a,b,_,d,_⟩ := mass_bounds hf hc
  rw [recenter (mem_ae_iff.mpr hf.1)]
  refine ⟨?_,neg_le_neg d,fun q ↦ ?_⟩
  · linarith only [total hf,mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  linarith only [total hf,sq_nonneg (μ.real (Icc 0 1)+q)]

theorem disk (hf : Feasible μ) (t u v : ℝ) :
    -box t-(u^2+v^2) ≤ (∫ x, score t x ∂fold μ) + 2*(u * re μ t + v * im μ t) := by
  have h := exact_power hf t
  unfold power at h
  linarith only [h,sq_nonneg (re μ t+u),sq_nonneg (im μ t+v)]

theorem ray (hf : Feasible μ) (p : 0 ≤ l) (q : 0 < h) (e : power μ t ∈ Icc l h)
    (a : sector μ t θ D) (b : D ≤ π/2) :
    cos D * (center l h + scale l h * box t) ≤
      project μ t θ - scale l h * cos D * ∫ x, score t x ∂fold μ := by
  have E := (sector_lines p q e a b).1
  rw [exact_power hf] at E
  linarith only [E]

end Ruler170.Harmonic
#print axioms Ruler170.Harmonic.ray
