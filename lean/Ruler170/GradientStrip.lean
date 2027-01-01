module

public import Ruler170.GradientPairNorm

/-!
# A displacement only affects two narrow strips

A row can meet each strip in a segment of length at most twice
the displacement tolerance. This estimate includes its endpoints.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Pair
open Ruler170.Stationary (b₀)

def ε : ℝ := 2.36e-39
def window (x : ℝ) := Icc (x-ε) (x+ε)
def flag (x : ℝ) := (window x).indicator (fun _ ↦ (1:ℝ))

theorem flag_nonneg (x y : ℝ) : 0 ≤ flag x y :=
  indicator_nonneg (fun _ _ ↦ zero_le_one) y

theorem flag_int (x : ℝ) : Integrable (flag x) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_ne_top)

theorem area (x : ℝ) : (∫ y, flag x y) = 2*ε := by
  rw [flag,window,integral_indicator measurableSet_Icc,setIntegral_const,
    Real.volume_real_Icc,smul_eq_mul,mul_one,show x+ε-(x-ε) = 2*ε by ring]
  exact max_eq_left (by norm_num [ε])

variable {b x y : ℝ}

theorem pulse_bound (p : 0 < b) (t : ℝ) :
    0 ≤ (pulse b).val t ∧ (pulse b).val t ≤ 1 := by
  change 0 ≤ (Icc b 1).indicator val t ∧ (Icc b 1).indicator val t ≤ 1
  by_cases h : t ∈ Icc b 1
  · rw [indicator_of_mem h]; exact ⟨(exp_pos _).le,size (p.le.trans h.1)⟩
  rw [indicator_of_notMem h]
  norm_num

theorem pair_bound (p : 0 < b) (x y : ℝ) :
    0 ≤ (pairKernel b).val x y ∧ (pairKernel b).val x y ≤ 1 := by
  simp only [pairKernel,strip,Array2.sym,block,fixed_val,one_mul]
  constructor <;> linarith only [(pulse_bound p (y-x)).1,(pulse_bound p (y-x)).2,
    (pulse_bound p (x-y)).1,(pulse_bound p (x-y)).2]

theorem outside (p : |b-b₀| ≤ ε) {t : ℝ} (h : t ∉ window b₀) :
    (pulse b).val t = (pulse b₀).val t := by
  obtain ⟨l,r⟩ := abs_le.mp p
  have E : t ∈ Icc b 1 ↔ t ∈ Icc b₀ 1 := by
    simp only [window,mem_Icc] at h ⊢
    grind
  simp only [pulse,indicator,E]

theorem strip (p : |b-b₀| ≤ ε) (x y : ℝ) :
    ((pairKernel b).val x y - (pairKernel b₀).val x y)^2 ≤ flag (x+b₀) y + flag (x-b₀) y := by
  have e : ε < b₀ := by norm_num [ε,b₀]
  have z : 0 < b := by linarith only [e,(abs_le.mp p).1]
  have H : |(pairKernel b).val x y - (pairKernel b₀).val x y| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith only [(pair_bound z x y).1,(pair_bound z x y).2,
      (pair_bound pos x y).1,(pair_bound pos x y).2]
  have A := pow_le_pow_left₀ (abs_nonneg _) H 2
  rw [sq_abs,one_pow] at A
  by_cases l : y ∈ window (x+b₀)
  · rw [flag,indicator_of_mem l]
    exact A.trans (le_add_of_nonneg_right (flag_nonneg ..))
  by_cases r : y ∈ window (x-b₀)
  · have R : flag (x-b₀) y = 1 := indicator_of_mem r _
    rw [R]
    exact A.trans (le_add_of_nonneg_left (flag_nonneg ..))
  have J : y-x ∉ window b₀ := by simp only [window,mem_Icc] at l ⊢; grind
  have K : x-y ∉ window b₀ := by simp only [window,mem_Icc] at r ⊢; grind
  simp only [pairKernel,Forms.strip,Array2.sym,block,fixed_val,one_mul,outside p J,outside p K,
    sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  exact add_nonneg (flag_nonneg ..) (flag_nonneg ..)

end Pair
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Pair.strip
