module

public import Ruler170.SmoothTent

/-! Compensación de los dos exponentes en soportes de semiancho 0,055. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Smooth
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Law (sway swing)

theorem cosh_top {x : ℝ} (a : |x| ≤ 0.055) : cosh (4*x) ≤ 1.025 := by
  have B : Wide.Bracket 0.055 1.246 1.2462 0.8024 0.8026 := by
    apply Wide.Bracket.of_approx <;> norm_num [Wide.approx]
  have C : |4*x| ≤ |4*(0.055:ℝ)| := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.055)]
    exact mul_le_mul_of_nonneg_left a (abs_nonneg _)
  apply (cosh_le_cosh.mpr C).trans
  rw [cosh_eq,← neg_mul]
  linarith only [B.up.2,B.down.2]

theorem Narrow.cost {f : ℝ → ℝ} (m : Narrow f) (a e : ℝ) :
    Spectral.weight (sway a e f) ≤ (1.025*(a^2+e^2)-2*a*e) * Spectral.weight f := by
  have I := (m.localize.signal a e).regular.second
  have J := m.regular.regular.second.const_mul (2*(1.025*(a^2+e^2)-2*a*e))
  have E := integral_mono_ae (I.add I.comp_neg) J (by
    filter_upwards [m.parity] with x hx
    change sway a e f x ^ 2 + sway a e f (-x) ^ 2 ≤ 2*(1.025*(a^2+e^2)-2*a*e)*f x ^ 2
    rw [sway,sway,mul_pow,mul_pow,hx,← add_mul]
    rcases le_or_gt |x| 0.055 with l|l
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have C := mul_le_mul_of_nonneg_right (cosh_top l) (add_nonneg (sq_nonneg a) (sq_nonneg e))
      rw [cosh_eq,← neg_mul] at C
      rw [Law.swing_sq,Law.swing_sq,neg_mul_neg,mul_neg,← neg_mul]
      linarith only [C]
    rw [m.short x l]
    simp)
  simp only [Pi.add_apply] at E
  rw [integral_add I I.comp_neg,integral_neg_eq_self (fun x ↦ sway a e f x ^ 2) volume,
    integral_const_mul] at E
  unfold Spectral.weight
  linarith only [E]

def wave (b w c a e : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (lo b w x*a + hi b w x*e) * f (x-c)

variable {f : ℝ → ℝ} (m : Narrow f) (b w c a e : ℝ)

include m in
theorem Narrow.wave_ok : Signal (wave b w c a e f) := by
  have H := m.regular.good.comp (measurable_id.sub_const c)
  have L := times (lo_ok b w) (Good.const a)
  have R := times (hi_ok b w) (Good.const e)
  exact times (Shares.plus L R) H

include m in
theorem Narrow.wave_bound :
    Spectral.weight (wave b w c a e f) ≤
      (1.025*(a^2 / Borel.weight b c + e^2*Borel.weight b c)+2*a*e)*Spectral.weight f := by
  let r := a*(√(Borel.weight b c))⁻¹
  let s := -e*√(Borel.weight b c)
  let F := sway r s f
  have P := weight_pos b c
  have J : 2*r*s = -2*a*e := by
    change 2*(a*(√(Borel.weight b c))⁻¹)*(-e*√(Borel.weight b c)) = _
    rw [show 2*(a*(√(Borel.weight b c))⁻¹)*(-e*√(Borel.weight b c)) =
      -2*a*e*((√(Borel.weight b c))⁻¹*√(Borel.weight b c)) by ring,
      inv_mul_cancel₀ (sqrt_pos_of_pos P).ne',mul_one]
  have E := m.cost r s
  rw [J,show r^2 = a^2 / Borel.weight b c by
        unfold r; rw [mul_pow,inv_pow,sq_sqrt P.le,div_eq_mul_inv],
      show s^2 = e^2*Borel.weight b c by unfold s; rw [mul_pow,neg_sq,sq_sqrt P.le],
      show -2*a*e = -(2*a*e) by ring,sub_neg_eq_add] at E
  refine le_trans ?_ E
  change _ ≤ ∫ x, F x ^ 2
  rw [← integral_sub_right_eq_self (fun x ↦ F x ^ 2) c]
  apply integral_mono (m.wave_ok b w c a e).regular.second
    ((m.localize.signal r s).regular.second.comp_sub_right c)
  intro x
  change wave b w c a e f x ^ 2 ≤ F (x-c)^2
  by_cases h : x ∈ Icc (b-w) (1+w)
  · apply le_of_eq
    simp only [wave,lo,hi,indicator_of_mem h,F,sway,r,s,Law.swing_offset]
    ring
  have Z : wave b w c a e f x = 0 := by simp [wave,lo,hi,h]
  rw [Z,zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

end Smooth

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Smooth.cosh_top
#check @Smooth.Narrow.cost
#check @Smooth.Narrow.wave_bound
#print axioms Smooth.cosh_top
#print axioms Smooth.Narrow.cost
#print axioms Smooth.Narrow.wave_bound
