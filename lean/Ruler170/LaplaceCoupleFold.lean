module

public import Ruler170.LaplaceCouple

/-! Las dos trazas del exceso dan el producto, descontada la parte uniforme. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Harmonic.Laplace
open SparseRulers Ruler170.Branches.Trees.RootArc

namespace Coupling

open Ruler170.Borel Ruler170.Dual

def anchor (s : ℂ) := Complex.exp (-s) * main s

theorem anchor_mul {s : ℂ} (nz : s ≠ 0) : anchor s * s = 1 - Complex.exp (-s)^2 := by
  rw [anchor,main,mul_assoc,div_mul_cancel₀ _ nz,mul_sub,← Complex.exp_add,
    neg_add_cancel,Complex.exp_zero,sq]

theorem two_paths (s : ℂ) (x : ℝ) :
    damp s (1-x) + damp s (1+x) = (2 * Complex.exp (-s)) * wave s x := by
  rw [wave,Complex.cosh,damp,damp,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_one,
    show -s*(1-x) = -s + s*x by ring,show -s*(1+x) = -s + -(s*x) by ring,
    Complex.exp_add,Complex.exp_add]
  ring

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℂ} (hf : Feasible μ) (nz : s ≠ 0)
include hf nz

theorem folded :
    (∫ x, damp s (1-x) ∂fold μ) + (∫ x, damp s (1+x) ∂fold μ) =
    2*(P μ s*Q μ s - anchor s) := by
  rw [← integral_add (on_segment (supported hf) (by unfold damp; fun_prop))
    (on_segment (supported hf) (by unfold damp; fun_prop))]
  simp_rw [two_paths]
  rw [integral_const_mul,exact_product hf nz,anchor]
  ring

theorem folded_plane (a b : ℝ) :
    action (fold μ)
      (view a b s (continuous_const.sub continuous_id : Continuous (fun x : ℝ ↦ 1-x)) +
       view a b s (continuous_const.add continuous_id : Continuous (fun x : ℝ ↦ 1+x))) =
    2*(plane a b (P μ s * Q μ s) - plane a b (anchor s)) := by
  have add (u v : ℂ) : plane a b u + plane a b v = plane a b (u+v) := by
    simp only [plane,Complex.add_re,Complex.add_im]
    ring
  rw [map_add,view_eval (supported hf),view_eval (supported hf),add]
  simp only [Pi.sub_apply,Pi.add_apply,folded hf nz]
  rw [two_mul (P μ s * Q μ s - anchor s)]
  simp only [plane,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring

end Coupling
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace.Coupling
#check @folded_plane
#print axioms anchor_mul
#print axioms two_paths
#print axioms folded
#print axioms folded_plane
