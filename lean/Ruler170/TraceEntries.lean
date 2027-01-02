module

public import Ruler170.ToeplitzPrim

/-!
# Normalisation of a matrix entry by the cell width
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Trace

theorem on_cell (i : Cell) (f g : ℝ → ℝ) (e : ∀ t ∈ cell i, f t = g t) :
    localInt f i = localInt g i := by
  rw [localInt,localInt,intervalIntegral.integral_of_le (strict _).le,
    intervalIntegral.integral_of_le (strict _).le,integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t h
  apply e
  simpa only [edge,cell,Nat.cast_add,Nat.cast_one] using h

theorem entry (K : Kernel) (i j : Cell) :
    K.operator.entry i j = localInt (K.eval (unit j)) i / √dx := by
  change dot (unit i) (K.apply (unit j)) = _
  rw [symm,coefficient,coeff_eq]
  exact congrArg (· / √dx) (on_cell i _ _ fun t h ↦ indicator_of_mem (fit i h) _)

def rect (i j : Cell) (F : ℝ → ℝ → ℝ) :=
  localInt (fun x ↦ localInt (F x) j) i / dx

theorem rect_entry (K : Kernel) (i j : Cell) :
    K.operator.entry i j = rect i j K.val := by
  have E : K.eval (unit j) = fun x ↦ localInt (K.val x) j / √dx := by
    funext x
    change dot (unit j) (K.val x) = _
    rw [symm,coefficient,coeff_eq]
  rw [entry,E,rect,localInt,localInt,intervalIntegral.integral_div,div_div,
    Real.mul_self_sqrt dx_pos.le]

theorem rect_eq {F G : ℝ → ℝ → ℝ} (i j : Cell)
    (e : ∀ x ∈ mesh, ∀ y ∈ mesh, F x y = G x y) : rect i j F = rect i j G := by
  unfold rect
  congr 1
  apply on_cell
  intro x hx
  exact on_cell j _ _ fun y hy ↦ e _ (fit i hx) _ (fit j hy)

end Trace
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Trace.rect_entry
