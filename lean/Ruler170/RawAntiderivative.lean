module

public import Ruler170.RawHomogeneous

/-! Primitiva entera de cada cuadrado entre extremos dependientes del parámetro. -/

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

open Ruler170.Exact

open RawPrice.Bundle

def volumeN : ℕ := (15).factorial * B^15
def den (i : ℕ) := volumeN / (i*B^i)

theorem volume_pos : (0:ℝ) < volumeN := by
  rw [volumeN,Nat.cast_mul,Nat.cast_pow]
  exact mul_pos (by exact_mod_cast Nat.factorial_pos _) (pow_pos base_pos _)

theorem den_eq {i : ℕ} (p : 0 < i) (h : i ≤ 15) (x : ℝ) :
    (den i:ℝ) * x^i = volumeN * (x/B)^i / (i:ℝ) := by
  have v := Nat.div_mul_cancel (mul_dvd_mul (Nat.dvd_factorial p h) (pow_dvd_pow B h))
  have g : (den i:ℝ) * (i*(B:ℝ)^i) = volumeN := by unfold den volumeN; exact_mod_cast v
  have m := base_pos
  have n : (0:ℝ) < i := by exact_mod_cast p
  rw [div_pow]
  field_simp
  linear_combination x^i*g

def fits : ℕ → Row Bundle → Bool
  | _,.nil => true
  | i,.cons _ f => decide (i < 15) && fits (i+1) f

def primitive (l r : Bundle) : ℕ → Row Bundle → Bundle
  | _,.nil => 0
  | i,.cons a f =>
    a*(int (den (i+1))*(Row.power (int 1) r (i+1) + -Row.power (int 1) l (i+1))) +
      primitive l r (i+1) f

theorem primitive_eq (t : ℝ) (l r : Bundle) (i : ℕ) (f : Row Bundle) (h : fits i f = true) :
    (interp t).read (primitive l r i f) = volumeN *
      (∫ x in ((interp t).read l / B)..((interp t).read r / B), x^i*(interp t).val f x) := by
  let M := interp t
  induction f generalizing i with
  | nil => simp only [primitive,Meaning.nil,Meaning.val_nil,mul_zero,intervalIntegral.integral_zero]
  | cons a f ih =>
    rw [fits,Bool.and_eq_true,decide_eq_true_eq] at h
    have e : (fun x : ℝ ↦ x^i * M.val (.cons a f) x) =
        (fun x ↦ M.read a * x^i + x^(i+1)*M.val f x) := by
      funext x
      rw [Meaning.val_cons,pow_succ]
      ring
    change M.read _ = _ * (∫ x in (M.read l/B)..(M.read r/B), x^i * M.val (.cons a f) x)
    have one : M.read (int 1) = 1 := by rw [show M = interp t from rfl,int_eq,Int.cast_one]
    rw [e,intervalIntegral.integral_add,intervalIntegral.integral_const_mul,integral_pow,
      primitive,M.add,M.mul,M.mul,M.add,M.neg,M.power _ _ one,M.power _ _ one]
    · have R := den_eq (i := i+1) (Nat.succ_pos i) h.1 (M.read r)
      have L := den_eq (i := i+1) (Nat.succ_pos i) h.1 (M.read l)
      have E : M.read (primitive l r (i+1) f) = _ := ih (i+1) h.2
      have D : M.read (int (den (i+1))) = (den (i+1):ℝ) := by simp [M,int_eq]
      rw [D,E]
      change _ = _ * (_ + ∫ x in (M.read l/B)..(M.read r/B), x^(i+1)*M.val f x)
      push_cast at R L ⊢
      linear_combination M.read a * R - M.read a * L
    · exact (continuous_const.mul (continuous_id.pow i)).intervalIntegrable _ _
    exact ((continuous_id.pow (i+1)).mul (M.continuous f)).intervalIntegrable _ _

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.den_eq
#check @RawPrice.primitive_eq
#print axioms RawPrice.den_eq
#print axioms RawPrice.primitive_eq
