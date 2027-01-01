module

public import Ruler170.LaplaceBudget

/-!
# An integer Taylor numerator for one complex step

The real and imaginary coordinates are kept integral. For an input z/d
the numerator after n+1 terms has denominator d^n n!.
-/

@[expose] public section
open Real Finset

namespace Ruler170.Harmonic.Laplace

structure Gaussian where
  x : ℤ
  y : ℤ
  deriving DecidableEq

namespace Gaussian

def add (a b : Gaussian) : Gaussian := ⟨a.x+b.x,a.y+b.y⟩
def sub (a b : Gaussian) : Gaussian := ⟨a.x-b.x,a.y-b.y⟩
def scale (a : Gaussian) (z : ℤ) : Gaussian := ⟨a.x*z,a.y*z⟩
def mul (a b : Gaussian) : Gaussian :=
  ⟨a.x*b.x-a.y*b.y, a.x*b.y+a.y*b.x⟩

def pow (z : Gaussian) : ℕ → Gaussian
  | 0 => ⟨1,0⟩
  | n+1 => (z.pow n).mul z

def weight (z : Gaussian) : ℤ := |z.x| + |z.y|
def poly (z : Gaussian) (d : ℕ) : ℕ → Gaussian
  | 0 => ⟨1,0⟩
  | n+1 => ((z.poly d n).scale ((n+1:ℕ)*d)).add (z.pow (n+1))

def denom (d n : ℕ) : ℕ := d^n * n.factorial

noncomputable section

def val (z : Gaussian) : ℂ := ⟨z.x,z.y⟩

@[simp] theorem val_x (z : Gaussian) : z.val.re = z.x := rfl
@[simp] theorem val_y (z : Gaussian) : z.val.im = z.y := rfl

@[simp] theorem val_add (a b : Gaussian) : (a.add b).val = a.val + b.val := by
  apply Complex.ext <;> simp [add]

@[simp] theorem val_sub (a b : Gaussian) : (a.sub b).val = a.val - b.val := by
  apply Complex.ext <;> simp [sub]

@[simp] theorem val_scale (a : Gaussian) (z : ℤ) : (a.scale z).val = a.val * z := by
  apply Complex.ext <;> simp [scale]

@[simp] theorem val_mul (a b : Gaussian) : (a.mul b).val = a.val * b.val := by
  apply Complex.ext <;> simp [mul]

@[simp] theorem val_pow (a : Gaussian) (n : ℕ) : (a.pow n).val = a.val ^ n := by
  induction n with
  | zero => apply Complex.ext <;> simp [pow]
  | succ n ih => rw [pow,val_mul,ih,pow_succ]

theorem norm_le (a : Gaussian) : ‖a.val‖ ≤ (a.weight:ℝ) := by
  simpa only [val_x,val_y,weight,Int.cast_add,Int.cast_abs] using
    Complex.norm_le_abs_re_add_abs_im a.val

theorem poly_eval (z : Gaussian) {d : ℕ} (p : 0 < d) (n : ℕ) :
    (z.poly d n).val / denom d n =
      ∑ m ∈ range (n+1), (z.val / d) ^ m / (m.factorial:ℂ) := by
  have hd : (d:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  induction n with
  | zero =>
    have e : (Gaussian.mk 1 0).val = 1 := by apply Complex.ext <;> simp
    simp [poly,denom,e]
  | succ n ih =>
    rw [poly,val_add,val_scale,val_pow,sum_range_succ,← ih,denom,denom,Nat.factorial_succ]
    have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    have h : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_pos n).ne'
    push_cast
    rw [div_pow]; field_simp
    ring

theorem poly_error (z : Gaussian) {d : ℕ} (p : 0 < d) (h : z.weight ≤ d) :
    ‖Complex.exp (z.val / d) - (z.poly d 21).val / denom d 21‖ ≤ 1/10^21 := by
  have h₀ : ‖z.val / d‖ ≤ 1 := by
    rw [norm_div,Complex.norm_natCast,div_le_one (by exact_mod_cast p : (0:ℝ) < d)]
    exact z.norm_le.trans (by exact_mod_cast h)
  rw [poly_eval z p]
  apply (Complex.exp_bound h₀ (n := 22) (by decide)).trans
  have k : ‖z.val / d‖ ^ 22 ≤ 1 := pow_le_one₀ (norm_nonneg _) h₀
  apply (mul_le_mul_of_nonneg_right k (by positivity)).trans
  norm_num [Nat.factorial]

end
end Gaussian
end Ruler170.Harmonic.Laplace

open Ruler170.Harmonic.Laplace.Gaussian
#check @poly_error
#print axioms poly_eval
#print axioms poly_error
