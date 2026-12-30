module

public import Ruler170.GapRateResult
public import Ruler170.ValueSeven

/-! Precio central uniforme conservando el coeficiente real de la fuerza. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace


namespace Price

theorem small_beta {s z : ℝ} (ns : 0 ≤ s) (h : s ≤ 0.004028)
    (n : 0 ≤ z) (q : z ≤ 0.0016) :
    (0.075*s + z*0.13 + z^2*25)^2 + 0.066368*60*z*s^2 ≤
      0.009454*s^2 + 0.14667*z^2 := by
  have E : 0.075*s + z*0.13 + z^2*25 ≤ 0.075*s + z*0.17 := by
    linarith only [mul_le_mul_of_nonneg_left q n]
  have C := pow_le_pow_left₀ (by positivity) E 2
  linarith only [C,mul_le_mul_of_nonneg_left h (mul_nonneg n ns),
    sq_nonneg (0.18*s-z),sq_nonneg s,sq_nonneg z,mul_nonneg ns n]

theorem cubic {z : ℝ} (l : 0.0016 ≤ z) (h : z ≤ 0.006212) :
    z*(0.13+25*z)^2 + 0.01511*z + 0.0356*0.004028 ≤ 0.14667*z := by
  have A := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h)
  have Z : 0 ≤ z := le_trans (by norm_num) l
  linarith only [A,mul_nonneg A Z,l]

theorem large_beta {s z : ℝ} (ns : 0 ≤ s) (h : s ≤ 0.004028)
    (l : 0.0016 ≤ z) (q : z ≤ 0.006212) :
    (0.075*s + z*0.13 + z^2*25)^2 + 0.066368*60*z*s^2 ≤
      0.009454*s^2 + 0.14667*z^2 := by
  have n : 0 ≤ z := le_trans (by norm_num) l
  have E := mul_le_mul_of_nonneg_left (cubic l q) n
  linarith only [E,mul_le_mul_of_nonneg_left h (mul_nonneg n ns),
    mul_le_mul_of_nonneg_left h (sq_nonneg z),mul_le_mul_of_nonneg_left h n,
    sq_nonneg s,sq_nonneg z,n,mul_nonneg ns n]

theorem center {v β : ℝ} (n : 0 ≤ v) (h : v ≤ 0.00001622) (b : |β| ≤ 0.006212) :
    5.70 * fee v * v + 0.1*v + (0.075*√v + |β| * 0.13 + β^2*25)^2/0.066368 ≤
      0.245*v - 60*|β| * v + 2.21*β^2 := by
  have a : √v ≤ 0.004028 := sqrt_le_iff.mpr ⟨by norm_num,h.trans (by norm_num)⟩
  have g : (0.075*√v + |β| * 0.13 + |β|^2*25)^2 + 0.066368*60*|β| * (√v)^2 ≤
      0.009454*(√v)^2 + 0.14667*|β|^2 := by
    rcases le_total |β| 0.0016 with l|l
    · exact small_beta (sqrt_nonneg _) a (abs_nonneg _) l
    exact large_beta (sqrt_nonneg _) a l b
  rw [sq_sqrt n,sq_abs] at g
  have r : fee v ≤ 0.00044696 := by unfold fee; split <;> norm_num
  rw [← le_sub_iff_add_le',div_le_iff₀ (by norm_num)]
  linarith only [g,mul_le_mul_of_nonneg_right r n,n,sq_nonneg β]

end Price

end Ruler170.Affine
open Ruler170.Affine
#check @Price.small_beta
#check @Price.cubic
#check @Price.large_beta
#check @Price.center
#print axioms Price.small_beta
#print axioms Price.cubic
#print axioms Price.large_beta
#print axioms Price.center
