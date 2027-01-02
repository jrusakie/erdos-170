module

public import Ruler170.SmoothResult

/-! Dos traslaciones con el mismo factor exponencial en toda la ventana, incluidas las colas. -/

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

def φ (u : Front) (x : ℝ) :=
  (√(Borel.weight u.b x))⁻¹ * (Law.flatLeft u).val x

def χ (u : Front) (x : ℝ) :=
  √(Borel.weight u.b x) * (u.shape.val 1 - u.shape.val x - u.shape.val 1*Law.afterOne.val x)

def move (f g : ℝ → ℝ) (q t x : ℝ) :=
  f x + g x - q*(f (x-t)+g (x+t))

def raw (u : Front) (t : ℝ) := screen u.b 0.055 (leftBase u t) (rightBase u t)

theorem left_ratio (b x t : ℝ) :
    exp (-2*t) * (√(Borel.weight b (x-t)))⁻¹ = (√(Borel.weight b x))⁻¹ := by
  rw [Ruler170.Wirtinger.Trace.weighted,Ruler170.Wirtinger.Trace.weighted,mul_inv,mul_inv,mul_left_comm,← exp_neg,← exp_neg,← exp_add]
  congr 2
  ring

theorem right_ratio (b x t : ℝ) :
    exp (-2*t) * √(Borel.weight b (x+t)) = √(Borel.weight b x) := by
  rw [Ruler170.Wirtinger.Trace.weighted,Ruler170.Wirtinger.Trace.weighted,mul_left_comm,← exp_add]
  congr 2
  ring

theorem identity (u : Front) {t x : ℝ} (p : 0 ≤ t)
    (hx : x ∈ Icc (u.b-0.055) (1+0.055)) :
    raw u t x = move (φ u) (χ u) (exp (-2*t)) t x := by
  rw [raw,screen,lo,hi,indicator_of_mem hx,indicator_of_mem hx,move,
    φ,χ,φ,χ,mul_add,← mul_assoc,← mul_assoc (exp _) (√_),left_ratio,right_ratio,
    plain_left u p,rightBase,add_val,sub_val,scale_val,back_at p]
  rw [show (shift (-t) u.shape).val x = u.shape.val (x+t) by
    exact congrArg u.shape.val (sub_neg_eq_add x t)]
  ring

theorem left_zero {u : Front} (e : Gap.Ends u) {x : ℝ} (hx : |x| < u.b) : φ u x = 0 := by
  rw [φ,Law.flatLeft,sub_val,e.left _ hx,scale_val,Law.jump_value,
    ite_eq_right (abs_lt.mp hx).2.not_ge,mul_zero,sub_zero,mul_zero]

theorem right_zero (u : Front) {x : ℝ} (hx : 1 < x) : χ u x = 0 := by
  rw [χ,(ref_piece u).off _ (fun p ↦ hx.not_ge p.2),Law.afterOne_eq,ite_eq_left hx,
    sub_zero,mul_one,sub_self,mul_zero]

theorem off (u : Front) (t : ℝ) {x : ℝ} (h : x ∉ Icc (u.b-0.055) (1+0.055)) :
    raw u t x = 0 := by simp [raw,screen,lo,hi,h]

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.identity
#check @RawPrice.left_zero
#check @RawPrice.right_zero
#check @RawPrice.off
#print axioms RawPrice.identity
#print axioms RawPrice.left_zero
#print axioms RawPrice.right_zero
#print axioms RawPrice.off
