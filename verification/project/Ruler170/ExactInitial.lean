module

public import Ruler170.ExactInput

/-!
# Checking the initial mass directly from the integer rows

The bound below is a closed proposition. It is not a field of the
certificate for the concrete executable approximation.
-/

@[expose] public section
namespace Ruler170.Exact.Short
open PolynomialTrial Stationary

def seed : Curve := curve input

def start : ℚ := total input

theorem sizes : input.all Panel.valid = true := by decide +kernel

theorem initial : (start:ℝ) = mass a₀ seed.val := sum_eq input sizes

theorem bound : |start - massRef| ≤ 2e-45 := by decide +kernel

end Ruler170.Exact.Short
#print axioms Ruler170.Exact.Short.sizes
#print axioms Ruler170.Exact.Short.initial
#print axioms Ruler170.Exact.Short.bound
