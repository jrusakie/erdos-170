module

public import Ruler170.RapidAccept

/-! Formato compacto de un ensayo. Los coeficientes llegan en la variable física, se expanden en la coordenada entera. -/

@[expose] public section
open Real MeasureTheory Set Filter
namespace Ruler170.Rapid
open Ruler170.Enclose Ruler170.Jets

/-- Para grado m y rejilla D se lleva cada coeficiente cᵢ a cᵢ D^(m-i).
La corrección del certificado vale incluso si las listas están mal formadas. -/
def expand (d : ℕ) : ℕ → Row → Row
  | _,[] => []
  | n,a::p => a*(d:ℤ)^n :: expand d (n-1) p

def fromRows (d m den : ℕ) (rows : Sheet) : Chart :=
  ⟨max 1 (den*d^m),lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),
    rows.map fun p ↦ (p.1,expand d m p.2)⟩

def offer (d m den : ℕ) (s z : ℤ) (g q : Sheet) (depth : ℕ) : Offer :=
  let D := max 1 d
  ⟨⟨D,lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),s⟩,fromRows D m den g,fromRows D m den q,
    (z:ℚ)/den,depth⟩

def tolerance (n : ℕ) : ℚ := (1/2:ℚ)^((n+1)/2+14)

def verify (n : ℕ) (p : Offer) : Option ℚ := Offer.certify n (tolerance n) p

theorem verify_error {n : ℕ} {p : Offer} {y : ℚ} (h : verify n p = some y) :
    |(y:ℝ)-Ruler170.Exact.Short.answer| < (1/2:ℝ)^n :=
  Offer.certified h

end Ruler170.Rapid
#print axioms Ruler170.Rapid.verify_error
