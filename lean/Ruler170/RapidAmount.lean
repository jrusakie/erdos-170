module

public import Ruler170.RapidPairRows
public import Ruler170.RapidTripleRows
public import Ruler170.RapidShift

/-! Lectura de la corrección por enteros. Las dos caras incluyen el error de Horner. -/

@[expose] public section
open Ruler170.Jets Ruler170.Exact.Short
namespace Ruler170.Rapid

def amount : ℚ := (1561017821103299203438135867850355403581919311661632284821158875284776770483 : ℚ) / 10^75

theorem upper :
    boundQ (joint massPairRows massTripleRows) ≤ budget - amount + 6e-76 := by
  decide +kernel

theorem lower :
    boundQ (Ruler170.Jets.scale (-1) (joint massPairRows massTripleRows)) ≤ -(budget - amount) + 6e-76 := by
  decide +kernel

theorem amount_error : |(amount:ℝ)-answer| ≤ 4.14e-75 :=
  shift_error massPairRows_ok massTripleRows_ok upper lower

theorem amount_bits {n : ℕ} (h : n ≤ 247) :
    |(amount:ℝ)-answer| < (1/2:ℝ)^n :=
  lt_of_le_of_lt amount_error (lt_of_lt_of_le (b:=(1/2:ℝ)^247)
    (by norm_num) (pow_le_pow_of_le_one (by norm_num) (by norm_num) h))

end Ruler170.Rapid
#print Ruler170.Rapid.amount
#print axioms Ruler170.Rapid.upper
#print axioms Ruler170.Rapid.lower
#print axioms Ruler170.Rapid.amount_error
#print axioms Ruler170.Rapid.amount_bits
