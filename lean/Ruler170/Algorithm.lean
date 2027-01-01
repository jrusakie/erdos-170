module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

/-!
# An integer algorithm independent of rulers, measures and real numbers

The grid and the statistic are from §6.2 of anonymous submission v2dery.
The executable enumeration, clipping and signed-digit rule serve the direct
series for the answer in this package. The resource cost grows very rapidly.
-/
namespace Ruler170
open Finset

/-- Ordinary, not cyclic, autocorrelation at a nonnegative lag. -/
def lag {m : ℕ} (a : Fin m → ℕ) (d : ℕ) : ℕ :=
  ∑ i : Fin (m-d), a ⟨i, i.isLt.trans_le (Nat.sub_le ..)⟩ *
    a ⟨i.val+d, by have := i.isLt; omega⟩

/-- All weak compositions, generated recursively by splitting off one part. -/
def statistic (m k K : ℕ) : ℕ :=
  (finAntidiagonal m K).sup fun a =>
    (range (k+1)).inf' nonempty_range_add_one (lag a)

def count (t : ℕ) : ℕ := statistic (t^3) (t^3-2*t+1) (t^4)

/-- Both division and square root here are integer operations. -/
def cut (t : ℕ) : ℕ := min (3*t) (Nat.sqrt (t^7 / count t))

def scale (n : ℕ) : ℕ := 48 * 2^n

def numerator (n : ℕ) : ℕ := (cut (scale n) + 24) / 48

def digit (n : ℕ) : ℤ := (numerator (n+1) : ℤ) - 2 * numerator n

end Ruler170
