module

public import Ruler170.SplineCurve

/-! Alineación exacta de las dos trazas en las 200 celdas. -/

@[expose] public section
open Real Set
namespace Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Borel CosInt Ruler170.Harmonic.Laplace

open Finset Ruler170.Gram.Digits

def tailWord (w : Word) : Word :=
  ⟨(w.val+2^159)/(radix:ℤ),w.lim⟩

def good (w : Word) := decide (w.lim < 2^159)

def cells (w : Word) := (w.add ((Word.const w.lim).sub (.scale w.lim (.below 200)))).accept

def Reads (w : Word) (j : ℕ) (x : ℤ) : Prop :=
  ∃ f : ℕ → ℤ, w.Rep f ∧ f j = x

variable {w z : Word} {f : ℕ → ℤ} {j : ℕ} {x y : ℤ}

theorem aligned (p : w.Rep f) (j : ℕ) : Reads w j (f j) := ⟨_,p,rfl⟩

private theorem floor_half (p : |x| < 2^159) (y : ℤ) :
    (x+(radix:ℤ)*y+2^159)/(radix:ℤ) = y := by
  have a : (radix:ℤ) = 2^159+2^159 := by decide
  obtain ⟨l,r⟩ := abs_lt.mp p
  have b : 0 ≤ x+2^159 := by linarith only [l]
  have c : x+2^159 < (radix:ℤ) := by linarith only [r,a]
  rw [add_right_comm,Int.add_mul_ediv_left _ _ (by decide : (radix:ℤ) ≠ 0),
    Int.ediv_eq_zero_of_lt b c,zero_add]

theorem neighbour (p : w.Rep f) (q : good w = true) (h : j < 200) :
    Reads (tailWord w) j (f (j+1)) := by
  let g (i : ℕ) := if i < 200 then f (i+1) else 0
  have a : |f 0| < 2^159 := (p.2 0 (by decide)).trans_lt (of_decide_eq_true q)
  refine ⟨g,⟨?_,?_⟩,ite_eq_left h⟩
  · rw [tailWord,p.1,show 201=200+1 by rfl,pack_succ,floor_half a]
    unfold pack
    rw [sum_range_succ (n := 200) (f := fun i ↦ g i * (radix:ℤ)^i)]
    rw [show g 200 = 0 by simp [g],zero_mul,add_zero]
    change (∑ i ∈ range 200, f (i+1) * (radix:ℤ)^i) = _
    apply sum_congr rfl
    intro i hi
    rw [show g i = f (i+1) from ite_eq_left (mem_range.mp hi)]
  intro i hi
  change |g i| ≤ w.lim
  by_cases k : i < 200
  · simpa only [g,ite_eq_left k] using p.2 (i+1) (by omega)
  rw [show g i = 0 from ite_eq_right k,abs_zero]
  exact (abs_nonneg _).trans (p.2 0 (by decide))

theorem Reads.add (a : Reads w j x) (b : Reads z j y) : Reads (w.add z) j (x+y) := by
  obtain ⟨_,f,rfl⟩ := a
  obtain ⟨_,g,rfl⟩ := b
  exact aligned (f.add g) j

theorem Reads.sub (a : Reads w j x) (b : Reads z j y) : Reads (w.sub z) j (x-y) := by
  obtain ⟨_,f,rfl⟩ := a
  obtain ⟨_,g,rfl⟩ := b
  exact aligned (f.sub g) j

theorem Reads.scale (a : Reads w j x) (k : ℤ) : Reads (Word.scale k w) j (k*x) := by
  obtain ⟨_,f,rfl⟩ := a
  exact aligned (f.scale k) j

theorem Reads.nonneg (a : Reads w j x) (h : j < 200) (b : cells w = true) : 0 ≤ x := by
  obtain ⟨_,f,rfl⟩ := a
  have z := (f.add (Word.rep_final 200 w.lim)).nonneg b j (by omega)
  rwa [ite_eq_left h,add_zero] at z

end Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Branches.Trees.Turn.Spline
#check @neighbour
#print axioms Ruler170.Branches.Trees.Turn.Spline.neighbour
#print axioms Reads.nonneg
