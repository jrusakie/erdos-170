module

public import Ruler170.TauDivide
public import Ruler170.LaplaceStep

/-! Giros cortos con la exponencial entera ya comprobada en LaplaceStep. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section

namespace Ruler170.Wirtinger.Trace
open Ruler170.Forms Ruler170.Spectral Ruler170.Borel
open Ruler170.Stationary (b₀)

namespace Tau

open Ruler170.Harmonic.Laplace

structure Spin where
  re : Ball
  im : Ball

def Rot (p : Spin) (t : ℝ) := Enc p.re (cos t) ∧ Enc p.im (sin t)

def rotor (a : Ball) : Gaussian := Gaussian.seed ⟨0,a.mid⟩ (10^26)

def liftCoord (a : Ball) (n : ℕ) (k : ℤ) : Ball :=
  ⟨k*10^8,n*(8*10^8+a.rad)⟩

def turn (a : Ball) (n : ℕ) : Spin :=
  let v := (rotor a).steps n
  ⟨liftCoord a n v.x,liftCoord a n v.y⟩

variable {a : Ball} {t : ℝ} {n : ℕ}

theorem angle_cost (h : Enc a t) (n : ℕ) :
    |(n:ℝ)*(a.mid/(base:ℝ)) - n*t| * base ≤ (n:ℝ)*a.rad := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← abs_of_pos base_pos,← abs_mul,abs_of_pos base_pos,sub_mul,
    div_mul_cancel₀ _ base_pos.ne',mul_comm t]
  exact h

theorem liftCoord_ok {x y : ℝ} {k : ℤ} (h : |(k:ℝ) - Gaussian.unit*x| ≤ 8*n)
    (g : |x-y| * base ≤ (n:ℝ)*a.rad) : Enc (liftCoord a n k) y := by
  have P := abs_le.mp h
  have R : |(x-y)*(base:ℝ)| ≤ (n:ℝ)*a.rad := by
    rwa [abs_mul,abs_of_pos base_pos]
  norm_num [Gaussian.unit] at P
  norm_num [liftCoord,Enc,abs_le,base]
  replace R := abs_le.mp R
  norm_num [base] at R
  constructor <;> linarith only [P.1,P.2,R.1,R.2]

theorem turn_ok (h : Enc a t) (b : |a.mid| ≤ base) (d : n ≤ 400) :
    Rot (turn a n) (n*t) := by
  let z : Gaussian := ⟨0,a.mid⟩
  let s := (a.mid:ℝ)/base
  have E : z.val / ((10^26:ℕ):ℂ) = (s:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [z,s,base]
  have F := Gaussian.seed_error z (by decide : 0 < (10:ℕ)^26)
    (by simpa [Gaussian.weight,z,base] using b)
  rw [E] at F
  have H := Gaussian.steps_error F (Complex.norm_exp_ofReal_mul_I s).le d
  rw [← Complex.exp_nat_mul,show (n:ℂ)*((s:ℂ)*Complex.I) =
      (↑((n:ℝ)*s) : ℂ)*Complex.I by push_cast; ring] at H
  have r := (Complex.abs_re_le_norm _).trans H
  have i := (Complex.abs_im_le_norm _).trans H
  simp only [Complex.sub_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero,Complex.exp_ofReal_mul_I_re] at r
  simp only [Complex.sub_im,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,
    zero_mul,add_zero,Complex.exp_ofReal_mul_I_im] at i
  constructor
  · exact liftCoord_ok r ((mul_le_mul_of_nonneg_right
      (abs_cos_sub_cos_le _ _) base_pos.le).trans (angle_cost h n))
  exact liftCoord_ok i ((mul_le_mul_of_nonneg_right
    (abs_sin_sub_sin_le _ _) base_pos.le).trans (angle_cost h n))

end Tau
end Ruler170.Wirtinger.Trace
open Ruler170.Wirtinger.Trace.Tau
#check @turn_ok
#print axioms liftCoord_ok
#print axioms turn_ok
