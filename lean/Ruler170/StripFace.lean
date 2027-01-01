module

public import Ruler170.StripTrio
public import Ruler170.FilterHomogeneous

/-! Identidades de escala para los dos precios certificados en una franja. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter Finset
open scoped Topology
namespace Strip

structure Face where
  den : ℤ
  beam : List ℤ
  lo : List ℤ
  hi : List ℤ

def ticks : ℤ := 10^15
def price (l : ℤ) := (l:ℝ)/(ticks:ℝ)

namespace Face
variable (f : Face) (q : Trio) (l : ℤ)

def sum0 := C 20000 * code q.a
def sum1 := sum0 q + C 121 * code q.c
def square0 := sum0 q * sum0 q
def square1 := sum1 q * sum1 q + C 4840000 * X * code q.b * code q.b

def debit (a : Code) :=
  C (l*(20000*grid64)^2*f.den) - C ticks * code f.beam * a

def matchesGrid :=
  decide (0 < f.den) &&
    equal (f.debit l (square0 q)) (code f.lo) &&
    equal (f.debit l (square1 q)) (code f.hi)

theorem basic (x : ℝ) :
    Rep x (sum0 q) (20000*eval q.a x) := by
  simpa only [sum0,Int.cast_ofNat] using (rep_C x 20000).times (rep x q.a)

theorem raised (x : ℝ) :
    Rep x (sum1 q) (20000*eval q.a x+121*eval q.c x) := by
  simpa only [sum1,Int.cast_ofNat] using (basic q x).plus ((rep_C x 121).times (rep x q.c))

theorem square_low (x : ℝ) :
    Rep x (square0 q) ((20000*(grid64:ℝ))^2*(realGrid q.a x)^2) := by
  rw [realGrid,show (20000*(grid64:ℝ))^2*(eval q.a x/(grid64:ℝ))^2 =
    (20000*eval q.a x)*(20000*eval q.a x) by have h := grid_pos;field_simp]
  exact (basic _ _).times (basic _ _)

theorem square_high (x : ℝ) :
    Rep x (square1 q) ((20000*(grid64:ℝ))^2*
      ((realGrid q.a x+0.00605*realGrid q.c x)^2+0.0121*x*(realGrid q.b x)^2)) := by
  have H := ((raised q x).times (raised q x)).plus
    ((((rep_C x 4840000).times (rep_X x)).times (rep x q.b)).times (rep x q.b))
  rw [Int.cast_ofNat] at H
  convert H using 1
  · rfl
  unfold realGrid
  have K := grid_pos
  field_simp
  ring

theorem single {x g w : ℝ} {a : Code} {p : List ℤ}
    (d : 0 < (f.den:ℝ)) (m : eval f.beam x = f.den*g)
    (s : Rep x a ((20000*(grid64:ℝ))^2*w)) (e : equal (f.debit l a) (code p) = true)
    (h : 0 ≤ eval p x) : g*w ≤ price l := by
  have P := ((rep_C x (l*(20000*grid64)^2*f.den)).minus
    (((rep_C x ticks).times (rep x f.beam)).times s)).eq (rep x p) e
  rw [← P,m] at h
  push_cast at h
  have T : 0 < (ticks:ℝ) := by norm_num [ticks]
  have B := grid_pos
  rw [price,le_div_iff₀ T]
  apply le_of_mul_le_mul_left _ (show 0 < (20000*(grid64:ℝ))^2*f.den by positivity)
  linarith only [h]

theorem priced {x g : ℝ} (h : f.matchesGrid q l = true)
    (m : eval f.beam x = f.den*g)
    (a : 0 ≤ eval f.lo x) (b : 0 ≤ eval f.hi x) :
    q.priced x g (price l) := by
  simp only [matchesGrid,Bool.and_eq_true,decide_eq_true_eq] at h
  have H : 0 < (f.den:ℝ) := by exact_mod_cast h.1.1
  exact ⟨f.single l H m (square_low q x) h.1.2 a,f.single l H m (square_high q x) h.2 b⟩

end Face

end Strip

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Strip.Face.square_low
#check @Ruler170.FinitePoly.Strip.Face.square_high
#check @Ruler170.FinitePoly.Strip.Face.priced
#print axioms Ruler170.FinitePoly.Strip.Face.square_low
#print axioms Ruler170.FinitePoly.Strip.Face.square_high
#print axioms Ruler170.FinitePoly.Strip.Face.priced
