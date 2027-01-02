module

public import Ruler170.FilterSwitch

/-! Primitivas de los momentos del perfil en los puntos de la lista de cortes. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

def padded : ℕ → List ℤ → List ℤ
  | 0,p => p
  | j+1,p => 0::padded j p

theorem pad_eval (j : ℕ) (p : List ℤ) (x : ℝ) :
    eval (padded j p) x = eval p x*x^j := by
  induction j with
  | zero => simp [padded]
  | succ j ih => rw [padded,eval,ih,Int.cast_zero];ring

def point (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::p => a*radixX^(p.length+1)+x*point x p

theorem point_eq (x : ℤ) (p : List ℤ) : (point x p:ℝ) = eval p (grid x)*radixX^p.length := by
  induction p with
  | nil => simp [point,eval]
  | cons a p ih =>
    rw [point,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_mul,ih,
      eval,List.length_cons,pow_succ,grid]
    have K := radix_pos
    field_simp

def alt (q : List ℤ) : ℤ → List ℤ → ℤ
  | i,[] => point radixX q - point i q
  | i,j::p => point j q-point i q-alt q j p

theorem alt_eq (q : List ℤ) (m : ℝ) (i : ℤ) (p : List ℤ) :
    (alt q i p:ℝ)/m = alternating (fun t ↦ (point t q:ℝ)/m) i p := by
  induction p generalizing i with
  | nil => rw [alternating,alt,Int.cast_sub,sub_div]
  | cons j p ih => rw [alternating,alt,Int.cast_sub,sub_div,ih,Int.cast_sub,sub_div]

structure Prim where
  d : ℤ
  q : List ℤ

namespace Prim

variable (t : Prim) (p : Panel) (j : ℕ)

def check := decide (0 < t.d) && equal (C t.d*code (padded j p.main)) (code (deriv t.q 1))
def den := t.d*p.d
def gridDen := t.den p*radixX^(0::t.q).length

theorem den_pos (u : p.Sound) (v : t.check p j = true) : 0 < (t.den p:ℝ) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at v
  rw [den,Int.cast_mul]
  exact mul_pos (by exact_mod_cast v.1) u.dpos

theorem grid_pos (u : p.Sound) (v : t.check p j = true) : 0 < (t.gridDen p:ℝ) := by
  rw [gridDen,Int.cast_mul,Int.cast_pow]
  exact mul_pos (t.den_pos p j u v) (pow_pos radix_pos _)

theorem at_real (u : p.Sound) (v : t.check p j = true) (a b : ℝ) :
    (∫ x in a..b, p.P x*x^j) = eval (0::t.q) b/t.den p-eval (0::t.q) a/t.den p := by
  have K := t.den_pos p j u v
  have P := u.dpos
  rw [← sub_div,eq_div_iff K.ne',mul_comm,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ eval_D t.q 0 x)
      ((eval_cont _).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro y _
  rw [check,Bool.and_eq_true] at v
  have J := ((rep_C y t.d).times (rep y (padded j p.main))).eq (rep _ _) v.2
  rw [pad_eval] at J
  simp only [den,Int.cast_mul,Panel.P,← J]
  field_simp

theorem at_grid (u : p.Sound) (v : t.check p j = true) (a b : ℤ) :
    (∫ x in grid a..grid b, p.P x*x^j) =
      (point b (0::t.q):ℝ)/t.gridDen p - (point a (0::t.q):ℝ)/t.gridDen p := by
  have K := t.den_pos p j u v
  have P := radix_pos
  rw [t.at_real p j u v,point_eq,point_eq,gridDen,Int.cast_mul,Int.cast_pow]
  field_simp

end Prim

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Prim.at_real
#check @Ruler170.FinitePoly.Prim.at_grid
#print axioms Ruler170.FinitePoly.Prim.at_real
#print axioms Ruler170.FinitePoly.Prim.at_grid
