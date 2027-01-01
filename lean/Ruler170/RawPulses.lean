module

public import Ruler170.RawAxisV

/-! Cambios de polinomio en coordenadas globales, leídos como impulsos en cada nudo. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace RawPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Jets

def factor : ℤ := 3628800
def big : ℤ := factor*10^199
def divE : ℤ := factor*10^30
def expPoly (e : Vec) (x : ℝ) := Enclose.eval e x / divE

def taylor : ℕ → Vec → Vec
  | _,[] => []
  | n,a::p => (a * n.factorial : ℤ) :: taylor (n+1) p

theorem tay (n : ℕ) (p : Vec) (x : ℝ) :
    Jets.val (taylor n p) n x = x^n * Enclose.eval p x := by
  induction p generalizing n with
  | nil => simp [taylor,Jets.val,Enclose.eval]
  | cons a p ih =>
    rw [taylor,Jets.val,ih,Enclose.eval,pow_succ]
    have K : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    push_cast
    field_simp

def changeRow (e p q : Vec) :=
  taylor 0 (Enclose.mul (10^157) (product e (Enclose.add q (Enclose.mul (-1) p))))

theorem changeRow_eq (e p q : Vec) (x : ℝ) :
    E (changeRow e p q) x = (big:ℝ) * expPoly e x * (ev q x - ev p x) := by
  rw [Jets.E,changeRow,tay,Enclose.eval_mul,product_eval,Enclose.eval_add,Enclose.eval_mul,
    ev,ev,expPoly]
  norm_num [big,divE,factor,denom]
  ring

def pulse (e p q : Vec) (n : ℕ) : Pulse := (n,Jets.move n (changeRow e p q))

def jump (n : ℕ) (p q : Vec) (x : ℝ) := if edge n ≤ x then ev q x - ev p x else 0

theorem pulse_ok (e p q : Vec) (n : ℕ) {x : ℝ} (h : x ≤ 2)
    (l : (changeRow e p q).length ≤ 60) :
    |atom (pulse e p q n) x - (big:ℝ) * expPoly e x * jump n p q x| ≤ 1e60 := by
  change |(if edge n ≤ x then Jets.E (Jets.move n (changeRow e p q)) (x-edge n) else 0) -
    (big:ℝ) * expPoly e x * jump n p q x| ≤ 1e60
  rw [jump]
  by_cases v : edge n ≤ x
  · rw [ite_eq_left v,ite_eq_left v,← changeRow_eq]
    have a := (advance (p := changeRow e p q) (Nat.zero_le n) ⟨v,h⟩).trans
      (Caps.finite _ l)
    rwa [Nat.sub_zero,show edge 0 = 0 by simp [edge],sub_zero] at a
  norm_num [v]

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.tay
#check @RawPrice.changeRow_eq
#check @RawPrice.pulse_ok
#print axioms RawPrice.tay
#print axioms RawPrice.changeRow_eq
#print axioms RawPrice.pulse_ok
