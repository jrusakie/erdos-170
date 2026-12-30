module

public import Ruler170.GradientSlopes

/-!
# The two jumps of the pair operator

An endpoint of an output interval can coincide with a moving jump.
For fixed endpoints the four exceptional inputs have zero measure.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Pair
open Ruler170.Stationary (b₀)

def jump (c w : ℝ) : Jump := ⟨false,c,fun _ ↦ w,measurable_const,|w|,fun _ ↦ le_rfl⟩

theorem jump_step (c w a b y : ℝ) :
    (jump c w).stepOn a b y = if a < y+c ∧ y+c ≤ b then w else 0 := by
  simp [Jump.stepOn,indicator,Jump.line,jump]

def plusLine := jump b₀ (val b₀/2)
def minusLine := jump (-b₀) (-(val b₀/2))

theorem jumps {a b y : ℝ} (l : a ∈ mesh) (r : b ∈ mesh) (p : a ≤ b) (t : y ∈ mesh)
    (u : y ≠ a+b₀) (v : y ≠ a-b₀) (w : y ≠ b+b₀) (z : y ≠ b-b₀) :
    (pairKernel b₀).val b y - (pairKernel b₀).val a y =
      change slope a b y + (minusLine.stepOn a b y + plusLine.stepOn a b y) := by
  have E := cross (sub_le_sub_left p y)
  have H := cross (sub_le_sub_right p y)
  have A : y-b ≤ b₀ ∧ b₀ < y-a ↔ a < y + -b₀ ∧ y + -b₀ ≤ b := by grind
  have B : a-y ≤ b₀ ∧ b₀ < b-y ↔ a < y+b₀ ∧ y+b₀ ≤ b := by
    grind
  simp only [A] at E
  simp only [B] at H
  rw [pair_val r t w z,pair_val l t u v,regular_change y p,
    minusLine,plusLine,jump_step,jump_step,show (if a < y + -b₀ ∧ y + -b₀ ≤ b then -(val b₀/2) else 0) =
      -(if a < y + -b₀ ∧ y + -b₀ ≤ b then val b₀/2 else 0) by split <;> simp]
  linarith only [E,H]

def jet : Jet (pairKernel b₀) where
  regular := slope
  count := 2
  jump := ![minusLine,plusLine]
  identity a l b r e := by
    filter_upwards [ae_restrict_mem (show MeasurableSet mesh from measurableSet_Icc),
      ae_restrict_of_ae (volume.ae_ne (a+b₀)),ae_restrict_of_ae (volume.ae_ne (a-b₀)),
      ae_restrict_of_ae (volume.ae_ne (b+b₀)),ae_restrict_of_ae (volume.ae_ne (b-b₀))]
      with y t u v w z
    rw [Fin.sum_univ_two]
    exact jumps l r e t u v w z

end Pair
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Pair.jet
