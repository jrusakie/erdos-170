module

public import Ruler170.StripOuter

/-! Dos desarrollos del mismo polinomio en los extremos del intervalo unidad. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter Finset
open scoped Topology
open Strip
namespace Tiny

def Joint (p q : List ℤ) := p.length = q.length ∧ ∀ t : ℝ, E p (-t) = E q (1-t)

theorem Joint.tail {a b : ℤ} {p q : List ℤ} (h : Joint (a::p) (b::q)) : Joint p q := by
  refine ⟨by simpa using h.1,?_⟩
  intro t
  have P := (E_D a p (-t)).comp t (hasDerivAt_id' t).neg
  have Q := (E_D b q (1-t)).comp t ((hasDerivAt_id' t).const_sub 1)
  have H : (fun y ↦ E (a::p) (-y)) = (fun y ↦ E (b::q) (1-y)) := funext h.2
  change HasDerivAt (fun y ↦ E (a::p) (-y)) _ _ at P
  rw [H] at P
  simpa only [mul_neg_one,neg_inj] using P.unique Q

def integral (q : List ℤ) (x : ℝ) : ℂ :=
  ∫ t in (0:ℝ)..1, (E q (1-t):ℂ)*phase x t

theorem integral_eq {x : ℝ} (h : 0 < x) {p q : List ℤ} (j : Joint p q) :
    integral q x = phase x 1 * Strip.edge (handle x) q - Strip.edge (handle x) p := by
  induction q generalizing p with
  | nil =>
    have H : p = [] := by simpa using j.1
    have Z : E [] = fun _ ↦ 0 := rfl
    simp [integral,Z,H,Strip.edge]
  | cons b q ih =>
    cases p with
    | nil => simp [Joint] at j
    | cons a p =>
      have A (t : ℝ) : HasDerivAt (fun y ↦ (E (b::q) (1-y):ℂ)) (-(E q (1-t):ℂ)) t := by
        simpa only [mul_neg_one,Complex.ofReal_neg] using!
          ((E_D b q (1-t)).comp t ((hasDerivAt_id' t).const_sub 1)).ofReal_comp
      have J := E_cont q
      have K := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u:=fun y ↦ (E (b::q) (1-y):ℂ)) (u':=fun y ↦ -(E q (1-y):ℂ))
        (v:=fun y ↦ handle x*phase x y) (v':=phase x)
        (a:=(0:ℝ)) (b:=1) (fun t _ ↦ A t) (fun t _ ↦ primitive_D h t)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by unfold phase; fun_prop) _ _)
      have F (t : ℝ) : -(E q (1-t):ℂ)*(handle x*phase x t) =
          (-handle x)*((E q (1-t):ℂ)*phase x t) := by ring
      rw [integral,K,← j.2 0,neg_zero,sub_self,E_zero,E_zero,
        show phase x 0 = 1 by simp [phase]]
      simp only [F,intervalIntegral.integral_const_mul,Complex.ofReal_intCast]
      rw [← integral,ih j.tail,Strip.edge,Strip.edge]
      ring

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.Joint.tail
#check @Ruler170.FinitePoly.Tiny.integral_eq
#print axioms Ruler170.FinitePoly.Tiny.Joint.tail
#print axioms Ruler170.FinitePoly.Tiny.integral_eq
