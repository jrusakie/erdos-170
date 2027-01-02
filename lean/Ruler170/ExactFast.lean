module

public import Ruler170.ExactDigits
public import Ruler170.RationalTable

/-!
# A short path using the integral of the input polynomial

Only a proved enclosure permits the rounded output to bypass the core
calculation. Equality with the prescribed bit sequence is exact.
-/

@[expose] public section
open MeasureTheory
namespace Ruler170.Exact
open PolynomialTrial Stationary

noncomputable def Curve.toSpline (h : Curve) : Spline :=
  ⟨h.length,fun i ↦ (h.get i).decode⟩

theorem Curve.toSpline_val (h : Curve) : h.toSpline.F = h.val := by
  funext t
  rw [Spline.right_sum]
  change ∑ i : Fin h.length, (h.get i).decode.right.run t = (h.map fun j ↦ j.val t).sum
  simp only [Gate.decoded]
  conv_rhs => rw [← List.ofFn_get h,List.map_ofFn,List.sum_ofFn]
  rfl

theorem Curve.ready (h : Curve) {d : Main} (checks : d.Tests) (E : d.h = h.toSpline) :
    Series.Narrow h.val d.v.F d.p.F := by
  rw [← h.toSpline_val,← E]
  exact checks.promote

def quick (h : Curve) : ℚ := aRef + Curve.total h bRef 1

def shortError : ℚ := 4e-43

def approximate (h : Curve) (n : ℕ) : ℚ :=
  if n ≤ 140 then quick h else compute h n

def guardCell (q err : ℚ) (n : ℕ) : Option ℤ :=
  let k := ⌊(2:ℚ)^n*q + 1/2⌋
  if (k:ℚ)-1/2+1/4294967296 ≤ 2^n*(q-err) ∧
     2^n*(q+err) ≤ (k:ℚ)+1/2-1/4294967296
  then some k else none

def readCell (h : Curve) (n : ℕ) : ℤ :=
  match guardCell (quick h) shortError n with
  | some k => k
  | none => numberAt h n

/-- The definition as an equality of functions. Applying it to a symbolic argument
does not ask the kernel to evaluate the comparisons inside `guardCell`. -/
theorem readCell_def : readCell = fun (h : Curve) (n : ℕ) ↦
    match guardCell (quick h) shortError n with
    | some k => k
    | none => numberAt h n := rfl

theorem guard_cases {o : Option ℤ} {z c : ℤ} (A : ∀ k, o = some k → k = c) (B : z = c) :
    (match (generalizing := false) o with
      | some k => k
      | none => z) = c := by
  cases o with
  | some k => exact A k rfl
  | none => exact B

def readBit (h : Curve) (n : ℕ) : ℤ := readCell h (n+1) - 2*readCell h n

variable {h : Curve} {v p : ℝ → ℝ} (T : Series.Narrow h.val v p)
include T

theorem quick_eq : (quick h:ℝ) = mass a₀ h.val := by
  rw [quick,Rat.cast_add,cast_a,Curve.total_val h bRef 1 (by norm_num [bRef]),
    cast_b,Rat.cast_one,intervalIntegral.integral_of_le (by norm_num [b₀]),
    ← integral_Icc_eq_integral_Ioc,setIntegral_eq_integral_of_forall_compl_eq_zero T.primal.off]
  rfl

theorem short_bound : |(quick h:ℝ) - number| < (shortError:ℝ) := by
  rw [quick_eq T,shortError,Rat.cast_ofScientific]
  have A := abs_lt.mp T.toTables.arc.enclosure.2.2.1
  have B := abs_le.mp T.mass_test
  unfold printed at A
  unfold centre at B
  apply abs_lt.mpr
  constructor <;> linarith only [A,B]

theorem precise (n : ℕ) : |(approximate h n:ℝ) - number| < (1/2:ℝ)^n := by
  unfold approximate
  split
  · next le =>
    refine (short_bound T).trans_le ?_
    have C : (shortError:ℝ) ≤ (1/2:ℝ)^140 := by norm_num [shortError]
    exact C.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) le)
  · exact accurate T n

theorem guard_eq {q err : ℚ} (E : |(q:ℝ) - number| < (err:ℝ)) {n : ℕ} {k : ℤ}
    (H : guardCell q err n = some k) : Series.code h.val n = k := by
  unfold guardCell at H
  dsimp only at H
  split at H
  · next K =>
    obtain rfl := Option.some.inj H
    have B := abs_lt.mp E
    apply T.cell (a := ((q-err:ℚ):ℝ)) (b := ((q+err:ℚ):ℝ))
    · rw [Rat.cast_sub]; linarith only [B]
    · rw [Rat.cast_add]; linarith only [B]
    · simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,
        Rat.cast_intCast,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr K.1
    · simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,
        Rat.cast_intCast,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr K.2
  · contradiction

theorem readCell_eq (n : ℕ) : readCell h n = Series.code h.val n :=
  (congrFun (congrFun readCell_def h) n).trans <|
    guard_cases (fun _ E ↦ (guard_eq T (short_bound T) E).symm) (numberAt_eq T n)

theorem readBit_eq (n : ℕ) : readBit h n = Series.bit h.val n := by
  rw [readBit,readCell_eq T,readCell_eq T,Series.bit]

end Ruler170.Exact
#print axioms Ruler170.Exact.precise
#print axioms Ruler170.Exact.readBit_eq
