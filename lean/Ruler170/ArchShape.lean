module

public import Ruler170.Fourier

/-! # A cosine arch, its envelope and its exact edge integral -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Harmonic
open Ruler170.Borel

def arch (w g t : ℝ) := if |t| < g then cos (w*t) else 0
def sharp (w g a z t : ℝ) :=
  if t < z-a then arch w g (t-z+a) else if z < t then arch w g (t-z) else 1
def price (w g a z : ℝ) := (1+sin (w*min g (1-z+a)))/w

structure Arch (w g a z : ℝ) : Prop where
  pos : 0 < w
  rad : 0 < g
  period : w*g = π/2
  cut : 0 < a
  span : a < 2*g
  start : a+g ≤ z
  stop : z ≤ 1

variable {w g a z : ℝ}

theorem arch_abs (w g t : ℝ) : |arch w g t| ≤ 1 := by
  unfold arch
  split_ifs
  · exact abs_cos_le_one _
  norm_num

theorem arch_meas (w g : ℝ) : Measurable (arch w g) :=
  Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const

theorem arch_good (w g z : ℝ) : Good (fun x ↦ arch w g (x-z)) :=
  ⟨(arch_meas w g).comp (by fun_prop : Measurable fun x : ℝ ↦ x-z),1,fun _ ↦ arch_abs ..⟩

theorem sharp_good (w g a z : ℝ) : Good (sharp w g a z) := by
  refine ⟨Measurable.ite measurableSet_Iio ((arch_meas w g).comp
    (by fun_prop : Measurable fun t : ℝ ↦ t-z+a))
    (Measurable.ite measurableSet_Ioi (arch_good w g z).meas measurable_const),1,fun t ↦ ?_⟩
  unfold sharp
  split_ifs
  · exact arch_abs ..
  · exact arch_abs ..
  norm_num

namespace Arch
variable (h : Arch w g a z)
include h

theorem nn (t : ℝ) : 0 ≤ arch w g t := by
  unfold arch
  split_ifs with i
  · apply cos_nonneg_of_mem_Icc
    rw [mem_Icc,← abs_le,abs_mul,abs_of_pos h.pos,← h.period]
    exact mul_le_mul_of_nonneg_left i.le h.pos.le
  exact le_rfl

theorem lower {t : ℝ} (u : |t| ≤ 3*g) : cos (w*t) ≤ arch w g t := by
  unfold arch
  split_ifs with i
  · exact le_rfl
  rw [← cos_abs,abs_mul,abs_of_pos h.pos]
  apply cos_nonpos_of_pi_div_two_le_of_le
  · rw [← h.period]
    exact mul_le_mul_of_nonneg_left (le_of_not_gt i) h.pos.le
  linarith only [mul_le_mul_of_nonneg_left u h.pos.le,h.period]

theorem mono {x y : ℝ} (e : |x| ≤ |y|) : arch w g y ≤ arch w g x := by
  by_cases i : |y| < g
  · have j := e.trans_lt i
    rw [arch,ite_eq_left i,arch,ite_eq_left j,← cos_abs,← cos_abs (w*x),abs_mul,abs_mul,
      abs_of_pos h.pos]
    exact cos_le_cos_of_nonneg_of_le_pi (mul_nonneg h.pos.le (abs_nonneg _))
      (by linarith only [mul_le_mul_of_nonneg_left i.le h.pos.le,h.period,pi_pos])
      (mul_le_mul_of_nonneg_left e h.pos.le)
  rw [arch,ite_eq_right i]
  exact h.nn _

theorem envelope {x : ℝ} (e : x ∈ Icc 0 a) (t : ℝ) : arch w g (t-z+x) ≤ sharp w g a z t := by
  unfold sharp
  split_ifs with p q
  · apply h.mono
    rw [abs_of_nonpos (show t-z+a ≤ 0 by linarith),
      abs_of_nonpos (show t-z+x ≤ 0 by linarith [e.2])]
    linarith [e.2]
  · apply h.mono
    rw [abs_of_nonneg (show 0 ≤ t-z by linarith),
      abs_of_nonneg (show 0 ≤ t-z+x by linarith [e.1])]
    linarith [e.1]
  exact (le_abs_self _).trans (arch_abs ..)

theorem as_indicator (b : ℝ) :
    (fun t ↦ arch w g (t-b)) =
      (Icc (b-g) (b+g)).indicator (fun t ↦ cos (w*(t-b))) := by
  funext t
  have E : t ∈ Icc (b-g) (b+g) ↔ |t-b| ≤ g := by
    rw [mem_Icc,abs_le]
    constructor <;> rintro ⟨p,q⟩ <;> constructor <;> linarith
  simp only [arch,indicator,E]
  split_ifs with p q r
  · rfl
  · exact (q p.le).elim
  · have e := le_antisymm r (le_of_not_gt p)
    rw [← cos_abs,abs_mul,abs_of_pos h.pos,e,h.period,cos_pi_div_two]
  rfl

theorem volume_bound {b : ℝ} (k : b ∈ Icc (z-a) z) :
    (∫ t in Icc (-1:ℝ) 1, arch w g (t-b)) ≤ price w g a z := by
  have i : g ≤ b := by linarith [k.1,h.start]
  have j := k.2.trans h.stop
  have l : b-g ≤ min (b+g) 1 := le_min (by linarith [h.rad]) (by linarith [h.rad])
  rw [h.as_indicator b,integral_indicator measurableSet_Icc,restrict_restrict measurableSet_Icc,
    Icc_inter_Icc,max_eq_left (show (-1:ℝ) ≤ b-g by linarith),integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le l,
    intervalIntegral.integral_comp_sub_right (fun x ↦ cos (w*x)),
    intervalIntegral.integral_comp_mul_left cos h.pos.ne',integral_cos,
    show b-g-b = -g by ring,mul_neg,h.period,sin_neg,sin_pi_div_two,smul_eq_mul]
  have r : min (b+g) 1-b ≤ min g (1-z+a) :=
    le_min (by linarith [min_le_left (b+g) 1]) (by linarith [min_le_right (b+g) 1,k.1])
  have y := mul_le_mul_of_nonneg_left r h.pos.le
  have s := sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [mul_le_mul_of_nonneg_left l h.pos.le,h.period])
    (by rw [← h.period]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) h.pos.le) y
  unfold price
  rw [sub_neg_eq_add,add_comm,← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (by linarith) h.pos.le

end Arch
end Ruler170.Harmonic
#print axioms Ruler170.Harmonic.Arch.volume_bound
