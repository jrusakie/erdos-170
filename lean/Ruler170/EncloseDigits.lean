module

public import Ruler170.EncloseOpen

/-!
# The executable series from the fixed residuals
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

namespace Residuals
variable (z : Residuals)
include z

theorem shortcut : Short.start = quick seed := by
  apply Rat.cast_injective (α := ℝ)
  rw [initial,quick_eq z.narrow]

theorem accuracy (n : ℕ) : |(Short.value n:ℝ) - number| < (1/2:ℝ)^n := by
  rw [Short.value,shortcut z]
  exact precise z.narrow n

theorem entry_eq (n : ℕ) : entry n = Series.code seed.val n := by
  rw [entry,shortcut z]
  exact readCell_eq z.narrow n

theorem bit_eq (n : ℕ) : bit n = Series.bit seed.val n := by
  rw [bit,entry_eq z,entry_eq z,Series.bit]

theorem term_eq (n : ℕ) : (term n:ℝ) = Series.summand seed.val n := by
  simp only [term,bit_eq z,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,
    Rat.cast_ofNat,Series.summand]

theorem answer_eq : Short.answer = number := by
  unfold Short.answer
  simp_rw [term_eq z]
  exact z.narrow.expansion_eq

end Residuals

end Ruler170.Enclose
#print axioms Ruler170.Enclose.Residuals.answer_eq
