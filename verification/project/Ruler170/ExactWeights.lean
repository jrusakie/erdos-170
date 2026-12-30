module

public import Ruler170.ExactChart

/-!
# Integer weights for the short integral

A common multiple is enough. Here we use 28 factorial since each
normalized row has at most 28 coefficients.
-/

@[expose] public section
namespace Ruler170.Exact.Short
open PolynomialTrial

def W : ℕ := Nat.factorial 28

def A : ℕ := 6266007736100923862551236322077038007956727214800062929

def B : ℕ := 10^45

def D : ℕ := A*10^55

def scaled : List ℤ → List ℤ
  | [] => [10^110]
  | z::zs => (z::zs).map (fun c ↦ c*A)

def row : List ℤ → Poly
  | [] => .nil
  | z::zs => .cons (z/D) (row zs)

def moment : ℕ → List ℤ → ℤ
  | _,[] => 0
  | n,z::zs =>
    z * (1-(-1 : ℤ)^(n+1)) * (↑(W/(n+1)):ℤ) + moment (n+1) zs

theorem Wpos : (0:ℚ) < W := by
  exact_mod_cast Nat.factorial_pos 28

theorem div_eq {n : ℕ} (H : n+1 ≤ 28) : (↑(W/(n+1)):ℚ) = (W:ℚ)/(n+1) := by
  apply (eq_div_iff (by positivity)).mpr
  exact_mod_cast Nat.div_mul_cancel (show n+1 ∣ W from Nat.dvd_factorial (Nat.succ_pos n) H)

theorem power (r : ℚ) (n : ℕ) : Row.power (id 1) r n = r^n := by
  induction n with
  | zero => rw [Row.power,pow_zero]; rfl
  | succ n ih => rw [Row.power,ih,pow_succ]

theorem Dpos : (0:ℚ) < D := by
  exact_mod_cast (show 0 < D by decide +kernel)

theorem formula (zs : List ℤ) (n : ℕ) (H : n+zs.length ≤ 28) :
    Row.primitive id (-1) 1 n (row zs) = (moment n zs:ℚ)/(D*W:ℚ) := by
  induction zs generalizing n with
  | nil => simp [row,Row.primitive,moment]
  | cons z zs ih =>
    rw [List.length_cons] at H
    rw [row,Row.primitive,power,power,ih (n+1) (by omega),moment]
    simp only [id_eq,one_pow,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow,
      Int.cast_neg,Int.cast_one,Int.cast_natCast,div_eq (show n+1 ≤ 28 by omega)]
    have hw := Wpos
    have d := Dpos
    field_simp
    ring

theorem area (zs : List ℤ) (H : zs.length ≤ 28) :
    (row (scaled zs)).area (-1) 1 = (moment 0 (scaled zs):ℚ)/(D*W:ℚ) := by
  apply formula
  cases zs <;> simp [scaled] at H ⊢
  omega

end Ruler170.Exact.Short
#print axioms Ruler170.Exact.Short.area
