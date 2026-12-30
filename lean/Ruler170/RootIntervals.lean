module

public import Ruler170.Balance
public import Ruler170.SineRatio

/-! # Initial modulus intervals for every frequency, before branching -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Harmonic
open SparseRulers

def ratio (t : ℝ) :=
  if t ≤ freq then (1-cos t)/(1-cos freq) else (t/freq)^2

theorem freq_pos : 0 < freq := by unfold freq; norm_num

theorem shift (t : ℝ) : 1 - cos t = 2 * sin (t/2)^2 := by
  have E := cos_two_mul_eq_one_sub (t/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at E
  linarith

theorem ratio_bound {t x : ℝ} (p : 0 < t) (h : x ∈ Icc (0:ℝ) 1) :
    loss t x ≤ ratio t * loss freq x := by
  rcases h.1.eq_or_lt with z|a
  · simp [← z,loss,score]
  have f := freq_pos
  have i : 0 < freq*x/2 := by positivity
  have j : freq*x/2 ≤ freq/2 := div_le_div_of_nonneg_right
    (mul_le_of_le_one_right f.le h.2) (by norm_num)
  have k : freq/2 < π := by linarith only [band.2.1]
  have A : t/freq * (freq*x/2) = t*x/2 := by field_simp
  have B : t/freq * (freq/2) = t/2 := by field_simp
  unfold loss score ratio
  rw [shift,shift (freq*x)]
  split_ifs with e
  · have E := compare_sine (div_pos p f).le ((div_le_one f).mpr e) i j k
    rw [A,B,div_le_div_iff₀ (sin_pos_of_pos_of_lt_pi i (j.trans_lt k))
      (sin_pos_of_pos_of_lt_pi (i.trans_le j) k)] at E
    have d : 0 ≤ sin (t*x/2) :=
      sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right e a.le)
          (by norm_num)) (j.trans k.le))
    have s := sin_pos_of_pos_of_lt_pi (i.trans_le j) k
    have q := pow_le_pow_left₀ (mul_nonneg d s.le) E 2
    rw [shift t,shift freq,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [q]
  have u : freq/2 ≤ π * sin (freq/2) := by
    have g := (lt_div_iff₀ f).mp band.2.2
    linarith only [g,mul_lt_mul_of_pos_left half_pos pi_pos,f]
  have E := scaled_sine i.le j k.le u ((one_le_div f).mpr (le_of_not_ge e))
  rw [A] at E
  have q := pow_le_pow_left₀ (abs_nonneg _) E 2
  rw [sq_abs] at q
  linarith only [q]

def base (t : ℝ) := max 0 (box t + leech - 2 - max (ratio t-1) 0*(2.43677664-leech))
def cap (t : ℝ) := box t + 0.43677664

theorem roots {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hu : (μ.real (Icc 0 1))^2 ≤ 2.43677664) {t : ℝ} (p : 0 < t) :
    power μ t ∈ Icc (base t) (cap t) :=
  ⟨max_le (power_nonneg ..) (lower_of_ratio hf hu (fun _ h ↦ ratio_bound p h)),upper hf hu t⟩

end Ruler170.Harmonic
#print axioms Ruler170.Harmonic.roots
