module

public import Ruler170.FilterReadMoments

/-! Un único test de momentos de una fila, con los mismos cortes para todos los valores absolutos. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

structure Book where
  cuts : Split
  t0 : Prim
  t1 : Prim
  t2 : Prim
  t4 : Prim

structure Tally (p : Panel) (a b c d e : ℤ) : Prop where
  norm : p.ordinary 0 = 1
  two : p.ordinary 2 ∈ Icc (0:ℝ) (fee d)
  four : p.ordinary 4 ∈ Icc (0:ℝ) (fee e)
  size : p.modulus 0 ≤ fee a
  first : p.modulus 1 ≤ fee b
  second : p.modulus 2 ≤ fee c

namespace Book

variable (q : Book) (p : Panel)

def clean :=
  q.cuts.check p && ordered 0 q.cuts.cuts && q.t0.check p 0 &&
    q.t1.check p 1 && q.t2.check p 2 && q.t4.check p 4

def debit (a b c d e : ℤ) :=
  q.t0.norm p && q.t2.positive p d && q.t4.positive p e &&
  q.t0.below p q.cuts a && q.t1.below p q.cuts b && q.t2.below p q.cuts c

theorem ok (s : p.Sound) {a b c d e : ℤ} (h : q.clean p = true)
    (j : q.debit p a b c d e = true) : Tally p a b c d e := by
  simp only [clean,Bool.and_eq_true] at h
  simp only [debit,Bool.and_eq_true] at j
  obtain ⟨⟨⟨⟨⟨u,v⟩,s0⟩,s1⟩,s2⟩,s4⟩ := h
  obtain ⟨⟨⟨⟨⟨f,g⟩,i⟩,x⟩,y⟩,z⟩ := j
  exact ⟨q.t0.unit_mass p s s0 f,q.t2.limits p 2 s s2 g,q.t4.limits p 4 s s4 i,
    q.t0.absolute p 0 q.cuts s s0 u v x,q.t1.absolute p 1 q.cuts s s1 u v y,
    q.t2.absolute p 2 q.cuts s s2 u v z⟩

end Book

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Book.ok
#print axioms Ruler170.FinitePoly.Book.ok
