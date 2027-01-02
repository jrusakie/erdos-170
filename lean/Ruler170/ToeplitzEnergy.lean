module

public import Ruler170.ToeplitzStencil

/-!
# The whole-line energy of a linear combination

Expand after multiplication. All cross terms are integrable
on the full line, although the proof needs only a bounded subinterval.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Spectral Ruler170.Shares
open FourierTransform
open scoped ComplexInnerProductSpace

namespace Band

variable (v : Cell → ℝ)

def gradient (v : Cell → ℝ) (x : ℝ) := ∑ i, v i * delta i x

theorem gradient_cont : Continuous (gradient v) :=
  continuous_finsetSum _ (fun _ _ ↦ continuous_const.mul (delta_cont _))

def piece (i j : Cell) (x : ℝ) := delta i x*delta j x*v i*v j

theorem piece_int (i j : Cell) : Integrable (piece v i j) :=
  (((delta_lp i).integrable_mul (delta_lp j)).mul_const _).mul_const _

theorem products (x : ℝ) : gradient v x ^ 2 = ∑ i, ∑ j, piece v i j x := by
  rw [gradient,sq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by unfold piece; ring

theorem row (i : Cell) : Integrable fun x ↦ ∑ j, piece v i j x :=
  integrable_finsetSum _ fun _ _ ↦ piece_int _ _ _

theorem gradient_sq : Integrable fun x ↦ gradient v x ^ 2 := by
  simp_rw [products]
  exact integrable_finsetSum _ fun _ _ ↦ row _ _

theorem energy : (dx/π)^2*(∫ x, gradient v x ^ 2) = Gram.value entry v := by
  simp_rw [products]
  rw [integral_finsetSum _ (fun i _ ↦ row v i),Finset.mul_sum,Gram.value]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ ↦ piece_int v i j),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [piece,integral_mul_const,← mul_assoc,gram]

end Band
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Band.energy
