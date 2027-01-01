module

public import Ruler170.RapidAmount
public import Ruler170.RapidReader

/-! Lectura inmediata hasta 247 bits y un verificador para precisión libre.
La garantía de error no exige una propiedad del proponente. -/

@[expose] public section
open Ruler170.Exact
namespace Ruler170.Rapid

def effective (gen : ℕ → Offer) (n : ℕ) : ℚ :=
  if n ≤ 247 then amount else
    match verify n (gen n) with
    | some y => y
    | none => Short.value n

theorem effective_error (gen : ℕ → Offer) (n : ℕ) :
    |(effective gen n:ℝ) - Short.answer| < (1/2:ℝ)^n := by
  rw [effective]
  split
  · exact amount_bits ‹n ≤ 247›
  cases h : verify n (gen n) with
  | none => exact Short.value_error _
  | some y => exact verify_error h

theorem verified_price {n : ℕ} (h : 247 < n) (gen : ℕ → Offer)
    {z : ℚ} (a : verify n (gen n) = some z) : effective gen n = z := by
  rw [effective,ite_eq_right h.not_ge,a]

end Ruler170.Rapid
#print axioms Ruler170.Rapid.effective_error
#print axioms Ruler170.Rapid.verified_price
