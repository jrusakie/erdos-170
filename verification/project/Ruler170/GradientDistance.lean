module

public import Ruler170.GradientStrip

/-!
# The pair-kernel error from the location of the endpoint alone
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Pair
open Ruler170.Stationary (b₀)

theorem tolerance {b : ℝ} (p : |b-b₀| ≤ ε) :
    distance (pairKernel b) (pairKernel b₀) ≤ (1e-10)^2 := by
  apply le_trans _ (show 4*ε ≤ (1e-10)^2 by norm_num [ε])
  apply hs_by_rows _ (by norm_num [ε])
  intro x _
  have E := (flag_int (x+b₀)).add (flag_int (x-b₀))
  apply le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) E.integrableOn
    (ae_of_all _ fun y ↦ by
      simpa only [Array2.kernel,Array2.add,Array2.scale,neg_one_mul,← sub_eq_add_neg,Pi.add_apply]
        using strip p x y))
  have g : ∀ y, 0 ≤ (flag (x+b₀) + flag (x-b₀)) y :=
    fun _ ↦ add_nonneg (flag_nonneg ..) (flag_nonneg ..)
  apply le_trans (setIntegral_le_integral E (ae_of_all _ g))
  simp only [Pi.add_apply]
  rw [integral_add (flag_int _) (flag_int _),area,area]
  linarith

end Pair
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Pair.tolerance
