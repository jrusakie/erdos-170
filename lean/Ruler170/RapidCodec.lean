module

public import Ruler170.RapidProgram

/-! Lectura de un ensayo propuesto como una lista de enteros. La
corrección del valor devuelto no presupone nada del origen de la lista. -/

@[expose] public section
namespace Ruler170.Rapid.Codec

def rows : ℕ → List ℤ → Option (Sheet × List ℤ)
  | 0, l => some ([], l)
  | k+1, j::n::l => do
    if n < 0 ∨ l.length < n.toNat then none else
    let (u,r) ← rows k (l.drop n.toNat)
    return ((j,l.take n.toNat)::u,r)
  | _+1, _ => none

def readSheet : List ℤ → Option (Sheet × List ℤ)
  | n::l => if n < 0 then none else rows n.toNat l
  | [] => none

def read : List ℤ → Option Offer
  | d::m::den::s::z::depth::r => do
    if d ≤ 0 ∨ m < 0 ∨ den ≤ 0 ∨ depth < 0 then none else
    let (g,u) ← readSheet r
    let (q,v) ← readSheet u
    if v.isEmpty then some (offer d.toNat m.toNat den.toNat s z g q depth.toNat)
    else none
  | _ => none

def decode (s : String) : Option Offer := do
  let l ← (s.splitToList (· == ' ')).mapM String.toInt?
  read l

def evaluate (n : ℕ) (s : String) : Option ℚ :=
  if n ≤ 247 then some amount else (decode s).bind (verify n)

theorem error {n : ℕ} {s : String} {y : ℚ} (e : evaluate n s = some y) :
    |(y:ℝ)-Exact.Short.answer| < (1/2:ℝ)^n := by
  rw [evaluate] at e
  split at e
  · rw [← Option.some.inj e]
    exact amount_bits ‹n ≤ 247›
  cases h : decode s with
  | none => simp [h] at e
  | some p =>
    rw [h] at e
    change verify n p = some y at e
    exact verify_error e

theorem returned {n : ℕ} {s : String} {y : ℚ} (h : evaluate n s = some y) :
    0 < (y.den:ℤ) ∧ |(y.num:ℝ)/y.den-Exact.Short.answer| < (1/2:ℝ)^n := by
  have E := error h
  rw [Rat.cast_def] at E
  exact ⟨by exact_mod_cast y.den_pos,E⟩

end Ruler170.Rapid.Codec
#print axioms Ruler170.Rapid.Codec.returned
