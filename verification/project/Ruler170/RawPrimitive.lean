module

public import Ruler170.RawTrial

/-! Primitivas enteras en una malla que contiene a la vez los nudos y los bordes de celda. -/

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

abbrev Vec := List ℤ

def product : Vec → Vec → Vec
  | [],_ => []
  | a::p,q => Enclose.add (Enclose.mul a q) (0 :: product p q)

theorem product_eval (p q : Vec) (x : ℝ) :
    Enclose.eval (product p q) x = Enclose.eval p x * Enclose.eval q x := by
  induction p with
  | nil => simp [product,Enclose.eval]
  | cons a p ih =>
    rw [product,Enclose.eval_add,Enclose.eval_mul,Enclose.eval,Enclose.eval,ih,Int.cast_zero]
    ring

theorem poly_cont (p : Vec) : Continuous (Enclose.eval p) :=
  continuous_iff_continuousAt.mpr fun x ↦ (Enclose.eval_D p x).continuousAt

def meshN : ℕ := 1252*B
def unitN : ℕ := (10).factorial * meshN ^ 10
def factorN (n : ℕ) := unitN / (n*meshN^n)
def atN (x : ℕ) : ℝ := x/(meshN:ℝ)

theorem mesh_pos : 0 < (meshN:ℝ) := by norm_num [meshN,B]
theorem unit_pos : 0 < (unitN:ℝ) := by
  have P := mesh_pos
  rw [unitN,Nat.cast_mul,Nat.cast_pow]
  positivity

theorem multiple {n : ℕ} (p : 0 < n) (l : n ≤ 10) (x : ℕ) :
    (factorN n:ℝ) * (x:ℝ)^n = unitN * (atN x)^n / (n:ℝ) := by
  have D : n*meshN^n ∣ unitN :=
    mul_dvd_mul (Nat.dvd_factorial p l) (pow_dvd_pow meshN l)
  have E := Nat.div_mul_cancel D
  have F : (factorN n:ℝ) * (n * (meshN:ℝ)^n) = unitN := by
    unfold factorN
    exact_mod_cast E
  have A := mesh_pos
  have C : (0:ℝ) < n := by exact_mod_cast p
  unfold atN
  rw [← F,div_pow]
  field_simp

def accum (x : ℕ) : ℕ → Vec → ℤ
  | _,[] => 0
  | n,a::p => a * ((factorN (n+1)*x^(n+1):ℕ):ℤ) + accum x (n+1) p

theorem accum_eq (l r : ℕ) (n : ℕ) (p : Vec) (s : n+p.length ≤ 10) :
    (∫ x in atN l..atN r, x^n * Enclose.eval p x) =
      ((accum r n p:ℝ) - accum l n p) / (unitN:ℝ) := by
  induction p generalizing n with
  | nil => simp [accum,Enclose.eval]
  | cons a p ih =>
    simp only [List.length_cons] at s
    have H (x : ℝ) : x^n * Enclose.eval (a::p) x =
        a*x^n + x^(n+1)*Enclose.eval p x := by rw [Enclose.eval,pow_succ]; ring
    simp_rw [H]
    rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,integral_pow,
      ih _ (by omega),accum,accum]
    · push_cast
      have R := multiple (n := n+1) (by omega) (by omega) r
      have L := multiple (n := n+1) (by omega) (by omega) l
      push_cast at R L
      rw [R,L]
      have P := unit_pos
      field_simp
      ring
    · exact (continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _
    exact ((continuous_id.pow (n+1)).mul (poly_cont p)).intervalIntegrable _ _

def partInt (l r : ℕ) (p : Vec) := if l < r then accum r 0 p - accum l 0 p else 0

theorem partInt_eq (l r : ℕ) (p : Vec) (s : p.length ≤ 10) :
    (∫ x in Ioo (atN l) (atN r), Enclose.eval p x) = (partInt l r p:ℝ) / unitN := by
  by_cases e : l < r
  · have E : atN l ≤ atN r :=
      div_le_div_of_nonneg_right (by exact_mod_cast e.le) mesh_pos.le
    have H := accum_eq l r 0 p (by omega)
    simp only [pow_zero,one_mul,intervalIntegral.integral_of_le E] at H
    rw [← integral_Ioc_eq_integral_Ioo,partInt,ite_eq_left e,Int.cast_sub,H]
  have E : atN r ≤ atN l := div_le_div_of_nonneg_right (by exact_mod_cast not_lt.mp e) mesh_pos.le
  simp [Ioo_eq_empty_of_le E,partInt,e]

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.product_eval
#check @RawPrice.accum_eq
#check @RawPrice.partInt_eq
#print axioms RawPrice.product_eval
#print axioms RawPrice.accum_eq
#print axioms RawPrice.partInt_eq
