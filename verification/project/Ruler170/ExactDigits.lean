module

public import Ruler170.ExactOrders
public import Ruler170.Expansion

/-!
# Computing with rationals at every precision

The trisection compares exact rationals with the same tie rule as the
real specification. No root, inverse over the reals or limiting value is
an argument of the executable functions.
-/

@[expose] public section
namespace Ruler170.Exact
open PolynomialTrial Stationary

def radius (j : ℕ) : ℚ := 0.000001 * (2/3:ℚ)^j

def choose (S : System) (h : Curve) (j : ℕ) (s : ℚ) : ℚ :=
  let u := s - radius j/3
  let v := s + radius j/3
  let k := 40+2*j
  if Moving.point S h k u ≤ Moving.point S h k v then u else v

def center (S : System) (h : Curve) : ℕ → ℚ
  | 0 => bRef
  | j+1 => choose S h j (center S h j)

def compute (h : Curve) (n : ℕ) : ℚ :=
  let S := System.prepare h
  Moving.point S h n (center S h (2*n))

def numberAt (h : Curve) (n : ℕ) : ℤ :=
  ⌊(2:ℚ)^n * compute h (n+32) + 1/2⌋

def digit (h : Curve) (n : ℕ) : ℤ :=
  numberAt h (n+1) - 2*numberAt h n

theorem radius_val (j : ℕ) : (radius j:ℝ) = Rate.halfWidth j := by
  simp [radius,Rate.halfWidth]

variable {S : System} {h : Curve} (ok : S.Correct h)
include ok

theorem choose_val (j : ℕ) (s : ℚ) :
    (choose S h j s : ℝ) = Rate.choose (scaled (Series.massAt h.val)) j s := by
  let u := s-radius j/3
  let v := s+radius j/3
  have E : (u:ℝ) = (s:ℝ)-Rate.halfWidth j/3 := by simp [u,radius_val]
  have F : (v:ℝ) = (s:ℝ)+Rate.halfWidth j/3 := by simp [v,radius_val]
  rw [Rate.choose,← E,← F,scaled,scaled,← Moving.point_val ok,← Moving.point_val ok]
  simp only [mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 10),Rat.cast_le]
  change ((if Moving.point S h (40+2*j) u ≤ Moving.point S h (40+2*j) v then u else v : ℚ):ℝ) = _
  split <;> rfl

theorem center_val (j : ℕ) :
    (center S h j : ℝ) = Rate.centre (scaled (Series.massAt h.val)) b₀ j := by
  induction j with
  | zero => rw [center,Rate.centre,cast_b]
  | succ j ih => rw [center,choose_val ok,ih,Rate.centre]

omit ok
variable {v p : ℝ → ℝ} (T : Series.Narrow h.val v p)

theorem floor_cast (x : ℚ) : ⌊(x:ℝ)⌋ = ⌊x⌋ := by
  apply Int.floor_eq_iff.mpr
  constructor
  · exact_mod_cast Int.floor_le x
  · exact_mod_cast Int.lt_floor_add_one x

include T

theorem compute_eq (n : ℕ) :
    (compute h n : ℝ) = Series.algorithm h.val n := by
  have A := System.correct T.mesh
  rw [compute,Series.algorithm,output,Moving.point_val A,center_val A]

theorem accurate (n : ℕ) :
    |(compute h n:ℝ) - number| < (1/2:ℝ)^n := by
  rw [compute_eq T]
  exact T.accuracy n

theorem numberAt_eq (n : ℕ) : numberAt h n = Series.code h.val n := by
  rw [numberAt,← floor_cast,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,
    Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,compute_eq T,Series.code]

theorem digit_eq (n : ℕ) : digit h n = Series.bit h.val n := by
  rw [digit,numberAt_eq T,numberAt_eq T,Series.bit]

end Ruler170.Exact

#print axioms Ruler170.Exact.compute_eq
#print axioms Ruler170.Exact.accurate
#print axioms Ruler170.Exact.digit_eq
