module

public import Ruler170.GramOctetSum
public import Ruler170.TraceAxisBudget

/-! Una máscara de datos y ocho certificados de fila por bloque. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets
open Ruler170.Spectral

open Ruler170.Wirtinger.Trace Ruler170.Wirtinger.Trace.IntegerAxes

def readRow (T : UpperTables) (G : ℕ → ℕ) (c e : ℕ) : ℕ :=
  let i := 8*c+e
  let n := 1416-i
  let H := T.row rowBase i n
  let P := H.pos + rowPlus n (2^32) (sums G c e n)
  let D := H.neg + rowMinus n (c+1) (dots G c e n)
  remainder rowBase n P D

def acceptRow (n X : ℕ) : Bool :=
  decide (1416*(2827335405+2^32) ≤ X % rowBase) &&
  decide (2*(X % rowBase) < rowBase) &&
  ((X / rowBase &&& mask rowBase (n-1) 33) == X / rowBase)

def allFrom (p : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | i, n+1 => p i && allFrom p (i+1) n

theorem each {p : ℕ → Bool} {s n : ℕ} (e : allFrom p s n = true) :
    ∀ j, s ≤ j → j < s+n → p j = true := by
  induction n generalizing s with
  | zero => intro j h k; omega
  | succ n ih =>
    rw [allFrom,Bool.and_eq_true] at e
    intro j h k
    rcases h.eq_or_lt with rfl|a
    · exact e.1
    exact ih e.2 j a (by omega)

def test (T : UpperTables) (G : ℕ → ℕ) (c : ℕ) : Bool :=
  ((G c &&& mask (2^72) (8*(1416-8*c)) 29) == G c) &&
  allFrom (fun e ↦ acceptRow (1416-(8*c+e)) (readRow T G c e)) 0 8

def Part (T : UpperTables) (G : ℕ → ℕ) (s n : ℕ) : Prop :=
  ∀ c, s ≤ c → c < s+n → test T G c = true

variable {T : UpperTables} {G : ℕ → ℕ} {s m n : ℕ}

theorem checked (e : allFrom (test T G) s n = true) : Part T G s n :=
  each e

theorem Part.join (a : Part T G s m) (b : Part T G (s+m) n) :
    Part T G s (m+n) := by
  intro c l u
  rcases lt_or_ge c (s+m) with h|h
  · exact a c l h
  exact b c h (by omega)

theorem Part.valid (h : Part T G 0 177) : Valid G := by
  intro a ha
  have E := h a (by omega) (by omega)
  rw [test,Bool.and_eq_true,beq_iff_eq] at E
  exact E.1

theorem Part.row (h : Part T G 0 177) (i : Cell) :
    let n := 1416-i.val
    let P := (T.code i).pos + rowPlus n (2^32) (sumsRow (data G) (i.val/8+1) i)
    let D := (T.code i).neg + rowMinus n (i.val/8+1) (dotRow (data G) (i.val/8+1) i)
    acceptRow n (remainder rowBase n P D) = true := by
  have E := h (i.val/8) (by omega) (by omega)
  rw [test,Bool.and_eq_true] at E
  have F := each E.2 (i.val%8) (by omega) (by omega)
  have l : 8*(i.val/8)+i.val%8 = i.val := by omega
  rw [readRow,l,h.valid.dots_eq l (by omega),h.valid.sums_eq l] at F
  exact F

/-- La prueba del signo requiere sólo la tabla ya certificada y las 177
    bandas. Ningún menor principal ni autovalor se toma como premisa. -/
theorem Part.upper {d : Six} {Z : Ruler170.Borel.Test} {r : ℝ}
    (h : Part d.full G 0 177) (e : d.ValidFor Z r) :
    UpperTest ((plan Z).sign 0.6219 r) := by
  apply e.upper (c := 2^32) (t := 33) le_rfl (by norm_num) h.valid.size
  intro i
  have a := h.row i
  simp only [acceptRow,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at a
  refine ⟨i.val/8+1,by omega,tail G i,?_,a.1.2,a.2⟩
  have b := a.1.1
  omega

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @checked
#check @Part.join
#check @Part.upper
#print axioms checked
#print axioms Part.valid
#print axioms Part.row
#print axioms Part.upper
