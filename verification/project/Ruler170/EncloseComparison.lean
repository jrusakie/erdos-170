module

public import Ruler170.EncloseLinear

/-!
# Exact cancellation of the quintic in local coordinates
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

def left : ℕ := 1602*10^41
def right : ℕ := 8398*10^41

def shift (u : Panel) := 3*((u.l:ℤ)+u.r-B)
def stretch (u : Panel) := 3*((u.r:ℤ)-u.l)
def base : ℤ := 2*B
def factor : ℤ := 1000*base^5
def diff (u : Panel) :=
  add (mul factor (scaled u.z)) (mul (-(D:ℤ)) (qpoly (shift u) (stretch u) base))

def compare (u : Panel) :=
  inspect u left right (diff u) ((D:ℤ)*factor) ⟨-440,440⟩ 5

theorem affine (u : Panel) (h : u.valid = true) (x : ℝ) :
    (shift u:ℝ) + stretch u * arg u x = (base:ℝ)*(3*x-3/2) := by
  have P : 0 < (u.r:ℝ)-u.l := sub_pos.mpr (by exact_mod_cast valid u h)
  simp only [shift,stretch,base,arg,Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_natCast,
    Int.cast_ofNat]
  field_simp
  ring

theorem coefficients (u : Panel) (h : u.valid = true) (x : ℝ) :
    eval (diff u) (arg u x) / (((D:ℤ)*factor:ℤ):ℝ) = height u x - quintic (3*x-3/2) := by
  have L : (factor:ℝ) = 1000*(base:ℝ)^5 := by push_cast [factor]; rfl
  have Q : 0 < (factor:ℝ) := by exact_mod_cast (show 0 < factor by decide +kernel)
  have P : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by decide +kernel)
  rw [diff,eval_add,eval_mul,eval_mul,eval_poly _ _ _ _ _ (affine u h x),← L,
    Int.cast_neg,Int.cast_mul,Int.cast_natCast,height]
  field_simp
  ring

theorem center : input.all compare = true := by decide +kernel

theorem plateau : forward.check right B ⟨1595460,1596340⟩ 2 = true := by decide +kernel

end Ruler170.Enclose
#print axioms Ruler170.Enclose.center
