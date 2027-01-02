module

public import Ruler170.BinTaylor

/-! # The constant, linear, quadratic, cosine and sine columns -/

@[expose] public section
open Real Set Finset
noncomputable section

namespace Ruler170.Bernstein

def quadratic (a b c : ℝ) : Row := fun i ↦ a+b*i+c*i*(i-1:ℝ)

theorem moment (n : ℕ) (x a b c : ℝ) :
    atZero n x (quadratic a b c) = a+b*n*x+c*n*(n-1:ℝ)*x^2 := by
  induction n generalizing a b c with
  | zero => simp [atZero,quadratic]
  | succ n ih =>
    have e : advance x (quadratic a b c) = quadratic (a+b*x) (b+2*c*x) c := by
      ext k
      simp only [advance,quadratic,Nat.cast_add,Nat.cast_one]
      ring
    rw [atZero,e,ih]
    push_cast
    ring

inductive Kind where
  | one
  | linear
  | square
  | cosine (ω d : ℝ) (p : |ω| ≤ 233)
  | sine (ω d : ℝ) (p : |ω| ≤ 233)

def point (i : ℕ) (x : ℝ) := (i+x)/125
def centre (i : ℕ) (ω d : ℝ) := ω*((2*(i:ℝ)+1)/250-d)

def Kind.read (z : ℝ) : Kind → ℝ
  | .one => 1
  | .linear => z
  | .square => z^2
  | .cosine ω d _ => cos (ω*(z-d))
  | .sine ω d _ => sin (ω*(z-d))

def Kind.coeff (i : ℕ) : Kind → Row
  | .one => fun _ ↦ U
  | .linear => quadratic (U*i/125:ℝ) (U/(19*125):ℝ) 0
  | .square => quadratic (U*i^2/125^2:ℝ) (2*U*i/(19*125^2):ℝ) (U/(19*18*125^2):ℝ)
  | .cosine ω d _ => column cos (centre i ω d) (ω/250)
  | .sine ω d _ => column sin (centre i ω d) (ω/250)

theorem Kind.absolute (q : Kind) {z : ℝ} (p : z ∈ Icc (0:ℝ) 1) : |q.read z| ≤ 1 := by
  cases q with
  | one => exact abs_one.le
  | linear => exact (abs_of_nonneg p.1).trans_le p.2
  | square =>
    rw [Kind.read,abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ p.1 p.2 _).trans_eq (one_pow _)
  | cosine => exact abs_cos_le_one _
  | sine => exact abs_sin_le_one _

theorem Kind.error (q : Kind) (i : ℕ) {x : ℝ} (u : x ∈ Icc (0:ℝ) 1) :
    |U*q.read (point i x) - atZero 19 x (q.coeff i)| ≤ 1 := by
  have E (ω d : ℝ) : ω*(point i x-d) = centre i ω d+ω/250*(2*x-1) := by
    unfold centre point
    ring
  have Z (ω : ℝ) (h : |ω| ≤ 233) : |ω/250| ≤ 233/250 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 250)]
    exact div_le_div_of_nonneg_right h (by norm_num)
  cases q with
  | one => simp [Kind.read,Kind.coeff,constant_row]
  | linear =>
    rw [Kind.read,Kind.coeff,moment,point]
    norm_num
    ring_nf
    norm_num
  | square =>
    rw [Kind.read,Kind.coeff,moment,point]
    norm_num
    ring_nf
    norm_num
  | cosine ω d p =>
    rw [Kind.read,Kind.coeff,E]
    exact column_error Real.contDiff_cos (abs_iteratedDeriv_cos_le_one _) _ _ _ (Z _ p) u
  | sine ω d p =>
    rw [Kind.read,Kind.coeff,E]
    exact column_error Real.contDiff_sin (abs_iteratedDeriv_sin_le_one _) _ _ _ (Z _ p) u

end Ruler170.Bernstein
#print axioms Ruler170.Bernstein.Kind.error
