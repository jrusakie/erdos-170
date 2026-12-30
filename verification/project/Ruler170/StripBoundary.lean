module

public import Ruler170.StripTest

/-! Integración por partes de una potencia dividida con simetría en los dos extremos. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter Finset
open scoped Topology
namespace Strip

open scoped ComplexConjugate

def handle (x : ℝ) : ℂ := Complex.I/x

theorem primitive_D {x : ℝ} (h : 0 < x) (t : ℝ) :
    HasDerivAt (fun y ↦ handle x * phase x y) (phase x t) t := by
  have P := ((((((hasDerivAt_id' t).const_mul x).neg).ofReal_comp).mul_const
    Complex.I).cexp).const_mul (handle x)
  have Q : handle x * (phase x t * (((-(x*1):ℝ):ℂ)*Complex.I)) = phase x t := by
    have H : (x:ℂ) ≠ 0 := by exact_mod_cast h.ne'
    unfold handle
    push_cast
    field_simp
    linear_combination -(phase x t) * Complex.I_sq
  rw [← Q]
  exact P

def parity (p : List ℤ) (s : ℝ) := ∀ t : ℝ, E p (1+t) = s * E p (1-t)

theorem parity.derivative {a : ℤ} {p : List ℤ} {s : ℝ} (h : parity (a::p) s) :
    parity p (-s) := by
  intro t
  have A : HasDerivAt (fun y ↦ E (a::p) (1+y)) (E p (1+t)) t := by
    simpa only [one_mul,mul_one] using!
      (E_D a p (1+t)).comp t ((hasDerivAt_id' t).const_add 1)
  have B : HasDerivAt (fun y ↦ E (a::p) (1-y)) (-E p (1-t)) t := by
    simpa only [mul_neg_one] using!
      (E_D a p (1-t)).comp t ((hasDerivAt_id' t).const_sub 1)
  have M : (fun y ↦ E (a::p) (1+y)) = (fun y ↦ s * E (a::p) (1-y)) := funext h
  rw [M] at A
  rw [A.unique (B.const_mul _)]
  ring

def draw (p : List ℤ) (x : ℝ) :=
  ∫ t in (-1:ℝ)..1, (E p (1-t):ℂ)*phase x t

theorem draw_step {a : ℤ} {p : List ℤ} {s x : ℝ} (h : parity (a::p) s)
    (u : 0 < x) :
    draw (a::p) x = handle x*(a*phase x 1 - s*a*phase x (-1) + draw p x) := by
  have A (t : ℝ) : HasDerivAt (fun y ↦ (E (a::p) (1-y):ℂ)) (-(E p (1-t):ℂ)) t := by
    simpa only [mul_neg_one,Complex.ofReal_neg] using!
      ((E_D a p (1-t)).comp t ((hasDerivAt_id' t).const_sub 1)).ofReal_comp
  have J := E_cont p
  have K := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u:=fun y ↦ (E (a::p) (1-y):ℂ)) (u':=fun y ↦ -(E p (1-y):ℂ))
    (v:=fun y ↦ handle x*phase x y) (v':=phase x)
    (a:=(-1:ℝ)) (b:=1) (fun t _ ↦ A t) (fun t _ ↦ primitive_D u t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold phase; fun_prop) _ _)
  have D : E (a::p) (1- -1) = s*a := by rw [sub_neg_eq_add,h 1,sub_self,E_zero]
  have F (t : ℝ) : -(E p (1-t):ℂ)*(handle x*phase x t) =
      (-handle x)*((E p (1-t):ℂ)*phase x t) := by ring
  rw [draw,K,D,sub_self,E_zero]
  simp only [F,intervalIntegral.integral_const_mul,Complex.ofReal_mul,Complex.ofReal_intCast,draw]
  ring

end Strip

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Strip.primitive_D
#check @Ruler170.FinitePoly.Strip.parity.derivative
#check @Ruler170.FinitePoly.Strip.draw_step
#print axioms Ruler170.FinitePoly.Strip.primitive_D
#print axioms Ruler170.FinitePoly.Strip.parity.derivative
#print axioms Ruler170.FinitePoly.Strip.draw_step
