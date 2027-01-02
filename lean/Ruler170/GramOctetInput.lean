module

public import Ruler170.GramOctetCheck
public import Ruler170.TauTables

/-! Los ejes y los otros seis perfiles admiten la misma expansión por mitades. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets

open Ruler170.Wirtinger.Trace Ruler170.Wirtinger.Trace.IntegerAxes
open Ruler170.Wirtinger.Trace.Panels.Cubic (wide spread spread_digit)

noncomputable section

def input (d : Six) : UpperTables :=
  ⟨d.tau,d.xi,d.zMinus,d.zPlus,d.theta,d.eta,wide (2^26) 1416 11 X,wide (2^26) 1416 11 W⟩

theorem expand_eq {n k : ℕ} (h : n ≤ 2^k) (z : ℕ) :
    Panels.Cubic.spread (2*2^26) k z % rowBase^n = packNat rowBase n (component z) := by
  rw [← recover,packNat,packNat]
  refine sum_congr rfl fun j hj ↦ ?_
  have P := (mem_range.mp hj).trans_le h
  exact congrArg (· * rowBase^j) (spread_digit (q := 2*2^26) (by decide)
    (le_trans (by decide) rowBase_floor) P z)

theorem axis_eq (z : ℕ) : wide (2^26) 1416 11 z = word z :=
  congrArg (fun x ↦ SignedWord.mk x (2^26*ones rowBase 1416))
    (expand_eq (n := 1416) (k := 11) (by decide) z)

theorem input_eq (d : Six) : input d = d.full := by
  rw [input,axis_eq,axis_eq]
  rfl

end

theorem total_congr {f g : ℕ → ℕ} {m : ℕ} (h : ∀ a < m, f a = g a) :
    Octets.total f m = Octets.total g m := by
  rw [Octets.total_eq,Octets.total_eq]
  exact sum_congr rfl (fun a ha ↦ h a (mem_range.mp ha))

theorem test_congr {T : UpperTables} {G F : ℕ → ℕ} {c : ℕ}
    (l : ∀ a < c+1, G a = F a) : test T G c = test T F c := by
  have E (a : ℕ) (ha : a < c+1) : strip G c a = strip F c a := by
    rw [strip,strip,l a ha]
  have R : readRow T G c = readRow T F c := by
    funext e
    have H := total_congr (f := fun a ↦ multiplier (strip G c a) e * strip G c a)
      (g := fun a ↦ multiplier (strip F c a) e * strip F c a)
      (m := c+1) (fun a ha ↦ by rw [E a ha])
    simp only [readRow,sums,dots,total_congr E,H]
  rw [test,test,l c (by omega),R]

theorem Part.replace {T : UpperTables} {G F : ℕ → ℕ} {s n : ℕ}
    (p : Part T G s n) (l : ∀ a < s+n, G a = F a) : Part T F s n := by
  intro c hc h
  rw [← test_congr (G := G) (fun a ha ↦ l a (by omega))]
  exact p c hc h

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @input_eq
#check @Part.replace
#print axioms axis_eq
#print axioms input_eq
#print axioms Part.replace
