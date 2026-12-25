module

public import Short170.Envelope
public import Short170.Leech

@[expose] public section

/-! # A signed binary expansion with a certified remainder for the answer itself -/
namespace Ruler170
open Short170 Finset Filter

noncomputable def trunc (n : ℕ) : ℝ := (numerator n : ℝ) / 2^n
noncomputable def term (n : ℕ) : ℝ := (digit n : ℝ) / 2^(n+1)
noncomputable def value : ℝ := numerator 0 + ∑' n, term n

theorem rounded (n : ℕ) :
    |(numerator n:ℝ) - 2^n*C| ≤ 5/8 := by
  have ht : 2 ≤ scale n := by
    have : 0 < (2:ℕ)^n := by positivity
    unfold scale
    omega
  obtain ⟨hl,hu⟩ := cut_bounds ht
  have hs : (scale n:ℝ) = 48*2^n := by simp [scale]
  rw [hs] at hl hu
  have hn : (48:ℝ)*numerator n ≤ cut (scale n) + (24:ℝ) := by
    exact_mod_cast (show 48*numerator n ≤ cut (scale n) + 24 by unfold numerator; omega)
  have hn' : (cut (scale n):ℝ) ≤ 48*numerator n + 23 := by
    exact_mod_cast (show cut (scale n) ≤ 48*numerator n + 23 by unfold numerator; omega)
  rw [abs_sub_le_iff]
  constructor <;> linarith only [hn,hn',hl,hu]

theorem digit_range (n : ℕ) : -1 ≤ digit n ∧ digit n ≤ 1 := by
  obtain ⟨h0,h1⟩ := abs_sub_le_iff.mp (rounded n)
  obtain ⟨h2,h3⟩ := abs_sub_le_iff.mp (rounded (n+1))
  rw [pow_succ] at h2 h3
  have hl : (-2:ℝ) < (digit n : ℝ) := by
    unfold digit
    push_cast
    linarith only [h0,h3]
  have hu : (digit n : ℝ) < 2 := by
    unfold digit
    push_cast
    linarith only [h1,h2]
  have : -2 < digit n ∧ digit n < 2 := by exact_mod_cast (And.intro hl hu)
  omega

theorem error (n : ℕ) : |trunc n - C| ≤ (5/8)/2^n := by
  have hp : (0:ℝ) < 2^n := by positivity
  rw [trunc, div_sub' hp.ne', abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right (rounded n) hp.le

theorem step (n : ℕ) : term n = trunc (n+1) - trunc n := by
  unfold term digit trunc
  push_cast
  rw [pow_succ]
  field_simp

private theorem at_zero : trunc 0 = (numerator 0 : ℝ) := by
  rw [trunc, pow_zero, div_one]

theorem partial_sum (n : ℕ) :
    (numerator 0:ℝ) + ∑ i ∈ range n, term i = trunc n := by
  simp_rw [step]
  rw [sum_range_sub, at_zero, add_sub_cancel]

theorem series : HasSum term (C - numerator 0) := by
  have h : Summable (fun n => trunc n - C) := by
    have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
      (by norm_num)).mul_left (5/8)
    apply hg.of_norm_bounded
    intro n
    rw [Real.norm_eq_abs, one_div_pow, ← div_eq_mul_one_div]
    exact error n
  have hs : Summable term := by
    have hh := (h.comp_injective (Nat.succ_injective)).sub h
    simpa only [Function.comp_def,sub_sub_sub_cancel_right,Nat.succ_eq_add_one,← step] using hh
  have ht := h.tendsto_atTop_zero.add_const C
  have ht' : Tendsto trunc atTop (nhds C) := by simpa using ht
  apply hs.hasSum_iff_tendsto_nat.mpr
  simpa only [step,sum_range_sub,at_zero] using (ht'.sub_const (numerator 0:ℝ))

private theorem first_quotient (j : ℕ) (hl : 71 < j) (hu : j ≤ 102) : (j + 24)/48=2 := by
  omega

theorem start : numerator 0=2 := by
  have hu := above (by decide : 2 ≤ 48)
  have hl := below (by decide : 2 ≤ 48)
  norm_num only [Nat.cast_ofNat] at hu hl
  have h : (71:ℝ) < cut 48 := by linarith [Leech.lower]
  have h' : (cut 48:ℝ) ≤ 102 := by linarith [coarse]
  have hlo : 71 < cut 48 := by exact_mod_cast h
  have hhi : cut 48 ≤ 102 := by exact_mod_cast h'
  rw [numerator,show scale 0=48 by simp [scale]]
  exact first_quotient _ hlo hhi

theorem value_eq : value = C := by
  rw [value, series.tsum_eq]
  ring

theorem absolute : Summable (fun n => |term n|) := series.summable.abs

theorem tail (n : ℕ) :
    |(numerator 0:ℝ) + ∑ i ∈ range n, term i - value| ≤ (5/8)/2^n := by
  rw [partial_sum, value_eq]
  exact error n

/-- Each n requests n binary places of absolute accuracy. This is a finite
integer program giving a numerator over the explicit denominator 2^n. -/
theorem effective (n : ℕ) : |(numerator n:ℝ) / 2^n - value| < 1 / 2^n := by
  rw [value_eq]
  exact (error n).trans_lt (div_lt_div_of_pos_right (by norm_num) (by positivity))

end Ruler170
