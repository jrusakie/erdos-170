module

public import Ruler170.Window
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# An elementary test using the polynomial that defines the window

We compute primitives of the polynomial and its product with a translate.
The formulas are exact, with no numerical input beyond the printed model.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section

namespace Ruler170.Quintic

def l : ℝ := 0.1602
def r : ℝ := 0.8398
def w : ℝ := 1.5959
def a : ℝ := 0.6266
def level : ℝ := 0.999899

def p (x : ℝ) : ℝ :=
  (-12363 + 50982*x + 198648*x^2 - 212976*x^3 - 45360*x^4 + 69984*x^5)/32000

theorem poly (x : ℝ) : p x = Stationary.quintic (3*x-3/2) := by
  unfold p Stationary.quintic
  ring

def mono (k : ℕ) (x : ℝ) := x^(k+1)/((k:ℝ)+1)

theorem mono' (k : ℕ) (x : ℝ) : HasDerivAt (mono k) (x^k) x := by
  unfold mono
  convert (((hasDerivAt_id' x).pow (k+1)).div_const ((k:ℝ)+1)) using 1
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one]
  field_simp

def V (k : ℕ) (x : ℝ) : ℝ :=
  ((-12363)*mono k x + 50982*mono (k+1) x + 198648*mono (k+2) x +
    (-212976)*mono (k+3) x + (-45360)*mono (k+4) x + 69984*mono (k+5) x)/32000

theorem V' (k : ℕ) (x : ℝ) : HasDerivAt (V k) (x^k*p x) x := by
  unfold V
  convert ((((((((mono' k x).const_mul (-12363)).add
    ((mono' (k+1) x).const_mul 50982)).add ((mono' (k+2) x).const_mul 198648)).add
    ((mono' (k+3) x).const_mul (-212976))).add ((mono' (k+4) x).const_mul (-45360))).add
    ((mono' (k+5) x).const_mul 69984)).div_const 32000) using 1
  simp only [pow_add,p]
  ring

theorem primitive (x : ℝ) : HasDerivAt (V 0) (p x) x := by
  simpa only [pow_zero,one_mul] using V' 0 x

/-- Coefficients of x in p(x+t), without the common denominator. -/
def b1 (t : ℝ) := 50982+397296*t-638928*t^2-181440*t^3+349920*t^4
def b2 (t : ℝ) := 198648-638928*t-272160*t^2+699840*t^3
def b3 (t : ℝ) := -212976-181440*t+699840*t^2
def b4 (t : ℝ) := -45360+349920*t

def H (t x : ℝ) :=
  p t*V 0 x + (b1 t*V 1 x + b2 t*V 2 x + b3 t*V 3 x +
    b4 t*V 4 x + 69984*V 5 x)/32000

theorem primitiveProd (t x : ℝ) : HasDerivAt (H t) (p x*p (x+t)) x := by
  unfold H
  convert ((primitive x).const_mul (p t)).add
    (((((((V' 1 x).const_mul (b1 t)).add ((V' 2 x).const_mul (b2 t))).add
      ((V' 3 x).const_mul (b3 t))).add ((V' 4 x).const_mul (b4 t))).add
      ((V' 5 x).const_mul 69984)).div_const 32000) using 1
  unfold p b1 b2 b3 b4
  ring

/-- The nonzero part of the continuous correlation in each of the
three strips. The interaction with the atom is added separately. -/
def left (t : ℝ) :=
  H t (r-t) - H t l + (V 0 r-V 0 (r-t))*w + (1-t-r)*w^2
def middle (t : ℝ) :=
  H t (r-t) - H t l + (V 0 (1-t)-V 0 (r-t))*w
def right (t : ℝ) := (V 0 (1-t)-V 0 l)*w

end Ruler170.Quintic
#print axioms Ruler170.Quintic.primitiveProd
