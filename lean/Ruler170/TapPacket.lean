module

public import Ruler170.TapEntries

/-! Paquetes compactos con sesgo y lectura exacta de cada una de sus cifras. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

open Ruler170.Gram.Digits

def check (b : ℕ) (f : ℕ → ℤ) : ℕ → ℕ → ℕ → Bool
  | _, 0, u => u == 0
  | s, n+1, u => decide ((u%(2*b):ℕ) = f s + (b:ℤ)) && check b f (s+1) n (u/(2*b))

def Chunk (b : ℕ) (f : ℕ → ℤ) (s n u : ℕ) : Prop :=
  ∀ i < n, (Gram.Digits.digit (2*b) u i : ℤ) = f (s+i) + (b:ℤ)

variable {f : ℕ → ℤ} {s n u b : ℕ}

theorem checked (e : check b f s n u = true) : Chunk b f s n u := by
  induction n generalizing s u with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at e
    intro i hi
    cases i with
    | zero => simpa only [Gram.Digits.digit,pow_zero,Nat.div_one,Nat.add_zero] using e.1
    | succ i =>
      rw [Gram.Digits.digit_succ,show s+i.succ = s+1+i by omega]
      exact ih e.2 i (by omega)

theorem Chunk.size (e : Chunk b f s n u) (p : 0 < b) {i : ℕ} (h : i < n) :
    |f (s+i)| ≤ (b:ℤ) := by
  have E := e i h
  have T : Gram.Digits.digit (2*b) u i < 2*b := Nat.mod_lt _ (by omega)
  rw [abs_le]
  omega

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.checked
#check @Cubic.Chunk.size
#print axioms Cubic.checked
#print axioms Cubic.Chunk.size
