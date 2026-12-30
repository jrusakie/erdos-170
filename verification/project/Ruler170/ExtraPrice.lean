module

public import Ruler170.CenterResult

/-! Aumento de la parte de energía que puede pagar el exceso, en ambos regímenes. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Extra

theorem low {s z : ℝ} (ns : 0 ≤ s) (h : s ≤ 0.004028)
    (n : 0 ≤ z) (q : z ≤ 0.0013) :
    (0.075*s + z*0.095 + z^2*30)^2 + 0.058408*60*z*s^2 ≤
      0.008319*s^2 + 0.12908*z^2 := by
  have E : 0.075*s + z*0.095 + z^2*30 ≤ 0.075*s + z*0.134 := by
    linarith only [mul_le_mul_of_nonneg_left q n]
  have C := pow_le_pow_left₀ (by positivity) E 2
  linarith only [C,mul_le_mul_of_nonneg_left h (mul_nonneg n ns),
    sq_nonneg (0.155*s-z),sq_nonneg s,sq_nonneg z,mul_nonneg ns n]

theorem cubic {z : ℝ} (l : 0.0013 ≤ z) (h : z ≤ 0.006212) :
    z*(0.095+30*z)^2 + 0.01813*z + 0.0284*0.004028 ≤ 0.12908*z := by
  have A := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h)
  have Z : 0 ≤ z := le_trans (by norm_num) l
  linarith only [A,mul_nonneg A Z,l]

theorem high {s z : ℝ} (ns : 0 ≤ s) (h : s ≤ 0.004028)
    (l : 0.0013 ≤ z) (q : z ≤ 0.006212) :
    (0.075*s + z*0.095 + z^2*30)^2 + 0.058408*60*z*s^2 ≤
      0.008319*s^2 + 0.12908*z^2 := by
  have n : 0 ≤ z := le_trans (by norm_num) l
  have E := mul_le_mul_of_nonneg_left (cubic l q) n
  linarith only [E,mul_le_mul_of_nonneg_left h (mul_nonneg n ns),
    mul_le_mul_of_nonneg_left h (sq_nonneg z),mul_le_mul_of_nonneg_left h n,
    sq_nonneg s,sq_nonneg z,n,mul_nonneg ns n]

theorem large {v β : ℝ} (n : 0 ≤ v) (h : v ≤ 0.00001622) (b : |β| ≤ 0.006212) :
    5.70 * fee v * v + 0.1*v + (0.075*√v + |β| * 0.095 + β^2*30)^2/0.058408 ≤
      0.245*v - 60*|β| * v + 2.21*β^2 := by
  have a : √v ≤ 0.004028 := sqrt_le_iff.mpr ⟨by norm_num,h.trans (by norm_num)⟩
  have g : (0.075*√v + |β| * 0.095 + |β|^2*30)^2 + 0.058408*60*|β| * (√v)^2 ≤
      0.008319*(√v)^2 + 0.12908*|β|^2 := by
    rcases le_total |β| 0.0013 with l|l
    · exact low (sqrt_nonneg _) a (abs_nonneg _) l
    exact high (sqrt_nonneg _) a l b
  rw [sq_sqrt n,sq_abs] at g
  have r : fee v ≤ 0.00044696 := by unfold fee; split <;> norm_num
  rw [← le_sub_iff_add_le',div_le_iff₀ (by norm_num)]
  linarith only [g,mul_le_mul_of_nonneg_right r n,n,sq_nonneg β]

theorem tiny {v β : ℝ} (n : 0 ≤ v) (h : v ≤ Assembly.cut 20000) (b : |β| ≤ 0.006212) :
    5.70 * fee v * v + 0.01*v + (0.025*√v + |β| * 0.095 + β^2*30)^2/0.058408 ≤
      v/20 - 5831*|β| *v + 2.21*β^2 := by
  have sm : v < Assembly.cut 358 := h.trans_lt Assembly.endpoints.2.2.2.1
  rw [fee,ite_eq_right sm.not_ge]
  have q : 0.025*√v + |β| * 0.095 + β^2*30 ≤ 0.025*√v + 0.282*|β| := by
    rw [← sq_abs β]
    linarith only [mul_le_mul_of_nonneg_left b (abs_nonneg β),abs_nonneg β]
  have s := pow_le_pow_left₀ (by positivity) q 2
  have r : (0.025*√v + 0.282*|β|)^2 ≤ 0.0022*v + 0.115*β^2 := by
    have H := sq_nonneg (0.21*√v-|β|)
    rw [sub_sq,mul_pow,sq_sqrt n,sq_abs] at H
    rw [add_sq,mul_pow,sq_sqrt n,mul_pow,sq_abs]
    linarith only [H,n,sq_nonneg β]
  have t := (tiny_square (a := |β|) n h).2
  rw [sq_abs] at t
  rw [← le_sub_iff_add_le',div_le_iff₀ (by norm_num)]
  linarith only [s,r,t,n,sq_nonneg β]

theorem pay {v β : ℝ} (h : v ∈ Ioc (0:ℝ) 0.00001622) (b : |β| ≤ 0.006212) :
    5.70 * fee v * v + Price.leakage v +
      (Price.ell v + |β| * 0.095 + β^2*30)^2/0.058408 ≤ Price.minimum v β := by
  unfold Price.ell Price.leakage Price.minimum
  by_cases a : v ≤ Assembly.cut 20000
  · rw [ite_eq_left a,ite_eq_left a,ite_eq_left a]
    exact tiny h.1.le a b
  rw [ite_eq_right a,ite_eq_right a,ite_eq_right a]
  exact large h.1.le h.2 b

end Extra

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Extra.large
#check @Extra.tiny
#check @Extra.pay
#print axioms Extra.large
#print axioms Extra.tiny
#print axioms Extra.pay
