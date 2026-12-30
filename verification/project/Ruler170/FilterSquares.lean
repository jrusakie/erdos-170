module

public import Ruler170.FilterCode

/-! Test de positividad con dos cuadrados, un factor de borde y un resto dominado. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

theorem radius (p : List ℤ) {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    |eval p x| ≤ (sumAbs p : ℝ) := by
  induction p with
  | nil => simp [eval,sumAbs]
  | cons a p ih =>
    rw [eval,sumAbs,Int.cast_add,Int.cast_abs]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg h.1]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (abs_nonneg _) h.2).trans ih)

structure Duo where
  k : ℤ
  l : ℤ
  u : List ℤ
  v : List ℤ
  c : ℤ
  r : List ℤ

namespace Duo
variable (s : Duo) {a b : Code} {x y z : ℝ}

def rhs : Code :=
  let u := code s.u
  let v := code s.v
  C s.l*((C 1-X)*(u*u)+X*(v*v))+code (s.c::s.r)

def test (p factor : Code) :=
  decide (0 < s.k ∧ 0 ≤ s.l ∧ sumAbs s.r ≤ s.c) && equal (C s.k*p) (factor*s.rhs)

theorem read (x : ℝ) : Rep x s.rhs
    (s.l*((1-x)*(eval s.u x)^2+x*(eval s.v x)^2)+eval (s.c::s.r) x) := by
  have U := rep x s.u
  have V := rep x s.v
  have H := ((rep_C x s.l).times ((((rep_C x 1).minus (rep_X x)).times
    (U.times U)).plus ((rep_X x).times (V.times V)))).plus (rep x (s.c::s.r))
  simpa only [rhs,Int.cast_one,sq] using H

theorem ok (e : s.test a b = true) (h : x ∈ Icc (0:ℝ) 1)
    (p : Rep x a y) (q : Rep x b z) (n : 0 ≤ z) : 0 ≤ y := by
  rw [test,Bool.and_eq_true] at e
  obtain ⟨hl,he⟩ := e
  obtain ⟨k,l,m⟩ := of_decide_eq_true hl
  have K : 0 < (s.k:ℝ) := by exact_mod_cast k
  have L : 0 ≤ (s.l:ℝ) := by exact_mod_cast l
  have H : 0 ≤ eval (s.c::s.r) x := by
    have B : |x*eval s.r x| ≤ (s.c:ℝ) := by
      rw [abs_mul,abs_of_nonneg h.1]
      exact ((mul_le_of_le_one_left (abs_nonneg _) h.2).trans (radius s.r h)).trans
        (by exact_mod_cast m)
    rw [eval]
    linarith only [(abs_le.mp B).1]
  have J := ((rep_C x s.k).times p).eq (q.times (s.read x)) he
  apply nonneg_of_mul_nonneg_right _ K
  rw [J]
  have hx := h.1
  have ht := sub_nonneg.mpr h.2
  positivity

end Duo

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Duo.ok
#print axioms Ruler170.FinitePoly.Duo.ok
