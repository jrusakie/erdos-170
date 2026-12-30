module

public import Ruler170.RawPairs

/-! Lectura exacta de polinomios ordinarios en la traslación con coeficientes de signo libre. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace RawPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact

open Jets (sumAbs sumAbs_pos sumAbs_add sumAbs_mul)

def radix : ℤ := 2^3072
def encode : Vec → ℤ
  | [] => 0
  | a::p => a + radix*encode p

theorem encode_add (p q : Vec) : encode (Enclose.add p q) = encode p + encode q := by
  induction p generalizing q with
  | nil => simp [Enclose.add,encode]
  | cons a p ih =>
    cases q with
    | nil => rw [Enclose.add,show encode [] = 0 from rfl,add_zero]
    | cons b q =>
      rw [Enclose.add,encode,encode,encode,ih]
      ring

theorem encode_mul (k : ℤ) (p : Vec) : encode (Enclose.mul k p) = k*encode p := by
  induction p with
  | nil => simp [Enclose.mul,encode]
  | cons a p ih =>
    change encode (k*a::Enclose.mul k p) = _
    rw [encode,encode,ih]
    ring

theorem encode_product (p q : Vec) :
    encode (product p q) = encode p * encode q ∧
    sumAbs (product p q) ≤ sumAbs p * sumAbs q := by
  induction p with
  | nil => simp [product,encode,sumAbs]
  | cons a p ih =>
    rw [product]
    constructor
    · rw [encode_add,encode_mul,encode,encode,ih.1]
      ring
    apply (sumAbs_add _ _).trans
    rw [sumAbs_mul,sumAbs,abs_zero,zero_add,sumAbs,add_mul]
    exact add_le_add le_rfl ih.2

theorem decode {p : Vec} (e : encode p = 0) (m : sumAbs p < radix) (x : ℝ) :
    Enclose.eval p x = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [sumAbs] at m
    rw [encode] at e
    have H := sumAbs_pos p
    have P := abs_nonneg a
    have R : 0 < radix := by unfold radix; positivity
    have U : encode p = 0 := by
      by_contra v
      have j : 1 ≤ |encode p| := by have k := abs_pos.mpr v; omega
      have w := mul_le_mul_of_nonneg_left j R.le
      rw [mul_one,← abs_of_pos R,← abs_mul,show radix * encode p = -a by omega,
        abs_neg,abs_of_pos R] at w
      omega
    rw [U,mul_zero,add_zero] at e
    rw [Enclose.eval,e,ih U (by omega)]
    simp

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.encode_product
#check @RawPrice.decode
#print axioms RawPrice.encode_product
#print axioms RawPrice.decode
