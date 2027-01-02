module

public import Ruler170.ExactInitial
public import Ruler170.FinePoints

/-!
# A closed rational program

Neither the limit nor its decimal expansion occurs in these functions.
The fast branch starts with the integer panels. Even the mass comparison
for the initial trial has been proved in the kernel.
-/

@[expose] public section
namespace Ruler170.Exact.Short
open PolynomialTrial Stationary

def value (n : ℕ) : ℚ := if n ≤ 140 then start else compute seed n

def entry (n : ℕ) : ℤ :=
  match guardCell start shortError n with
  | some k => k
  | none => numberAt seed n

/-- The definition as an equality of functions, as for `readCell_def`. -/
theorem entry_def : entry = fun n ↦
    match guardCell start shortError n with
    | some k => k
    | none => numberAt seed n := rfl

theorem entry_code {v p : ℝ → ℝ} (T : Series.Narrow seed.val v p) (E : start = quick seed)
    (n : ℕ) : entry n = Series.code seed.val n :=
  (congrFun entry_def n).trans <|
    guard_cases (fun _ K ↦ (guard_eq T (E ▸ short_bound T) K).symm) (numberAt_eq T n)

def bit (n : ℕ) : ℤ := entry (n+1) - 2*entry n

def term (n : ℕ) : ℚ := (bit n:ℚ)/2^(n+1)

noncomputable def answer : ℝ := 2 + ∑' n, (term n:ℝ)

variable {d : Main} (checks : d.Core) (identity : d.h = seed.toSpline)
include identity

theorem initial_bound : |mass a₀ d.h.F - centre| ≤ 2e-45 := by
  rw [identity,Curve.toSpline_val,← initial]
  simpa only [Rat.cast_abs,Rat.cast_sub,cast_mass,Rat.cast_ofScientific] using
    (Rat.cast_le (K := ℝ)).mpr bound

include checks

theorem narrow : Series.Narrow seed.val d.v.F d.p.F := by
  rw [← Curve.toSpline_val,← identity]
  exact checks.promote (initial_bound identity)

theorem shortcut : start = quick seed := by
  apply Rat.cast_injective (α := ℝ)
  rw [initial,quick_eq (narrow checks identity)]

theorem accuracy (n : ℕ) : |(value n:ℝ) - number| < (1/2:ℝ)^n := by
  rw [value,shortcut checks identity]
  exact precise (narrow checks identity) n

theorem entry_eq (n : ℕ) : entry n = Series.code seed.val n :=
  entry_code (narrow checks identity) (shortcut checks identity) n

theorem bit_eq (n : ℕ) : bit n = Series.bit seed.val n := by
  rw [bit,entry_eq checks identity,entry_eq checks identity,Series.bit]

theorem term_eq (n : ℕ) : (term n:ℝ) = Series.summand seed.val n := by
  simp only [term,bit_eq checks identity,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,
    Rat.cast_ofNat,Series.summand]

theorem answer_eq : answer = number := by
  unfold answer
  simp_rw [term_eq checks identity]
  exact (narrow checks identity).expansion_eq

end Ruler170.Exact.Short
#print axioms Ruler170.Exact.Short.accuracy
#print axioms Ruler170.Exact.Short.answer_eq
