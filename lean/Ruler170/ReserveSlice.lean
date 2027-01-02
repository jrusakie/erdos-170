module

public import Ruler170.ReserveMoveY

/-! Una segunda diferencia de una lectura se reparte entre dos incrementos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Reserve
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact



theorem left_int {g : ℝ → ℝ} (P : Integrable g) (f : Test) (x : ℝ) :
    Integrable (fun y ↦ g y * f.val (y-x)) := Borel.product P (shift x f)

theorem left_eval {g : ℝ → ℝ} (P : Integrable g) (f : Test) (x : ℝ) :
    (Borel.slice (signed g P) f).val x = ∫ y, g y * f.val (y-x) :=
  signed_read g P (shift x f)

theorem distribute {g : ℝ → ℝ} (P : Integrable g) (f : Test) (x z : ℝ) :
    Shift.second (Borel.slice (signed g P) f).val x z =
      -(∫ y, inc g z y * inc f.val z (y-x)) := by
  have E (a : ℝ) :
      (∫ y, g (y+z) * f.val (y-a)) = (Borel.slice (signed g P) f).val (a+z) := by
    rw [left_eval,← integral_add_right_eq_self (fun y ↦ g y*f.val (y-(a+z))) z]
    simp only [add_sub_add_right_eq_sub]
  have V := P.comp_add_right z
  have J (a : ℝ) : Integrable (fun y ↦ g (y+z) * f.val (y-a) - g y*f.val (y-a)) :=
    (left_int V f a).sub (left_int P f a)
  simp only [inc,show ∀ y : ℝ, y-x+z = y-(x-z) by intro; ring,mul_sub,sub_mul]
  rw [integral_sub (J _) (J _),integral_sub (left_int V _ _) (left_int P _ _),
    integral_sub (left_int V _ _) (left_int P _ _),E,E,sub_add_cancel,Shift.second]
  simp only [left_eval]
  ring

theorem distribute_bound {g : ℝ → ℝ} (P : Integrable g) (f : Test) (x z : ℝ)
    {w : ℝ → ℝ} (I : Integrable w)
    (h : ∀ y, |inc g z y| * |inc f.val z (y-x)| ≤ w y) :
    |Shift.second (Borel.slice (signed g P) f).val x z| ≤ ∫ y, w y := by
  rw [distribute,abs_neg,← norm_eq_abs]
  exact norm_integral_le_of_norm_le I (ae_of_all _ fun y ↦ by
    rw [norm_eq_abs,abs_mul]
    exact h y)

theorem inc_off {g : ℝ → ℝ} {a z y : ℝ} (P : Piece a g) (p : 0 ≤ z)
    (h : y ∉ Icc (a-z) 1) : inc g z y = 0 := (inc_piece P p).off _ h

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.left_eval
#check @Reserve.distribute
#check @Reserve.distribute_bound
#check @Reserve.inc_off
#print axioms Reserve.left_eval
#print axioms Reserve.distribute
#print axioms Reserve.distribute_bound
#print axioms Reserve.inc_off
