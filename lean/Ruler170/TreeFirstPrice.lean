module

public import Ruler170.TreePhaseGrid
public import Ruler170.TreeEvenRoot

/-!
# The angular band and price for the first child

The three disks and the chord are the proposed row A of notice 3-2.
The secant scale and its intercept use the squared moduli, and all
trigonometric bounds in the price are proved at the stated arguments.
-/

@[expose] public section
open Real Set
noncomputable section

namespace Ruler170.Branches.Trees.First
open Harmonic CosInt RootArc

theorem band_low : 0.2916 ≤ Harmonic.base tone :=
  le_trans (by norm_num) tone_base

theorem box_lower : -0.12525 ≤ box tone := by
  rw [box,ite_eq_right tone_pos.ne',le_div_iff₀ tone_pos]
  exact le_trans (by unfold tone freq; norm_num : -0.12525*tone ≤ 2*(-0.6331))
    (mul_le_mul_of_nonneg_left tone_sine (by norm_num))

theorem band_high : Harmonic.cap tone ≤ 0.3136 := by
  have a := Even.sine_upper (k := 9) (by decide) (by decide)
  rw [show Even.angle 9 = tone by norm_num [Even.angle,tone]] at a
  have q : Even.sineUp 9 ≤ -(63:ℤ)*10^22 := by decide +kernel
  have v := a.trans (Int.cast_le (R := ℝ) |>.mpr q)
  have f : sin tone ≤ -0.63 := by
    norm_num [S] at v
    linarith only [v]
  rw [Harmonic.cap,box,ite_eq_right tone_pos.ne',← le_sub_iff_add_le,
    div_le_iff₀ tone_pos]
  exact le_trans (mul_le_mul_of_nonneg_left f (by norm_num))
    (by unfold tone freq; norm_num)

theorem scale_eq : Harmonic.scale 0.2916 0.3136 = 10/11 := by
  have h : √(0.2916:ℝ) = 0.54 := (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    (by norm_num)
  have u : √(0.3136:ℝ) = 0.56 := (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    (by norm_num)
  norm_num [Harmonic.scale,h,u]

theorem center_eq : Harmonic.center 0.2916 0.3136 = (10/11)*(0.54*0.56) := by
  have e : √((0.2916:ℝ)*0.3136) = 0.54*0.56 :=
    (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [Harmonic.center,scale_eq,e]

theorem chord_cos : 0.7451 ≤ cos 0.73 := by
  have a := cosine_error (P := 73) (Q := 100) (by decide) (by decide)
  have e : (7451:ℤ)*10^20 + tol ≤ cosine 73 100 := by decide +kernel
  have b := Int.cast_le (R := ℝ) |>.mpr e
  have c := (abs_le.mp a).2
  rw [show ((73:ℕ):ℝ)/((100:ℕ):ℝ) = 0.73 by norm_num] at c
  norm_num [S,tol] at b c
  linarith only [b,c]

private theorem sine10 (p : ℕ) (v : ℤ) (lo : 16 ≤ p) (hi : p ≤ 640)
    (test : cosine (p*10^9-15707963268) (10^10) + 2*(tol:ℤ) ≤ v*10^20) :
    sin ((p:ℝ)/10) ≤ (v:ℝ)/10^4 := by
  have a : 15707963268 ≤ p*10^9 := by omega
  have b : p*10^9-15707963268 ≤ 64*10^10 := by omega
  have e := cosine_error (by decide : 0 < 10^10) b
  have eq : ((p*10^9-15707963268:ℕ):ℝ) / ((10^10:ℕ):ℝ) = (p:ℝ)/10 - 1.5707963268 := by
    rw [Nat.cast_sub a]
    push_cast
    ring
  rw [eq] at e
  have u : |((p:ℝ)/10 - π/2) - ((p:ℝ)/10 - 1.5707963268)| ≤ 1/10^9 := by
    rw [abs_le]
    constructor <;> linarith only [pi_gt_d20,pi_lt_d20]
  have h := mul_le_mul_of_nonneg_left (le_of_abs_le ((abs_cos_sub_cos_le _ _).trans u)) pos.le
  rw [cos_sub_pi_div_two,mul_sub] at h
  have z := (Int.cast_le (R := ℝ)).mpr test
  have y := (abs_le.mp e).1
  norm_num [S,tol] at h y z
  linear_combination (h+y+z)/10^24

theorem disk₁ : box 11 ≤ -0.1817 := by
  have e := sine10 110 (-9999) (by decide) (by decide) (by decide +kernel)
  rw [show ((110:ℕ):ℝ)/10 = 11 by norm_num] at e
  norm_num [box] at e ⊢
  linarith only [e]

theorem disk₂ : box 17 ≤ -0.113 := by
  have e := sine10 170 (-9613) (by decide) (by decide) (by decide +kernel)
  rw [show ((170:ℕ):ℝ)/10 = 17 by norm_num] at e
  norm_num [box] at e ⊢
  linarith only [e]

theorem disk₃ : box 4.3 ≤ -0.426 := by
  have e := sine10 43 (-9161) (by decide) (by decide) (by decide +kernel)
  rw [show ((43:ℕ):ℝ)/10 = 4.3 by norm_num] at e
  norm_num [box] at e ⊢
  linarith only [e]

def price : ℝ :=
  0.141*(2+1.56027794204*1.5610178219) +
    2.071*(cos 0.73 * (Harmonic.center 0.2916 0.3136 + Harmonic.scale 0.2916 0.3136 * box tone)) +
    1.768*(-box 11-(-0.504)^2) + 0.061*(-box 17-0.57^2) +
    3.857*(-box 4.3-(-0.103)^2)

theorem paid : 0.5 ≤ price + √2.43677664*(-0.011) + 0.43677664*(-4.15) := by
  have s : √(2.43677664:ℝ) ≤ 1.56102 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have p := mul_le_mul chord_cos
    (add_le_add_right (mul_le_mul_of_nonneg_left box_lower (by norm_num : (0:ℝ) ≤ 10/11))
      ((10/11)*(0.54*0.56))) (by norm_num) (le_trans (by norm_num) chord_cos)
  rw [price,center_eq,scale_eq]
  linarith only [p,disk₁,disk₂,disk₃,s]

end Ruler170.Branches.Trees.First

open Ruler170.Branches.Trees.First
#check @paid
#print axioms band_low
#print axioms band_high
#print axioms paid
