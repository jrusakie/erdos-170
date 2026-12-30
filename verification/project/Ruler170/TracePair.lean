module

public import Ruler170.TraceRules

/-!
# The linear triangular average for the pair term
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Trace
open Ruler170.Stationary (b₀)

def both (s : ℝ) := ((pulse b₀).val s + (pulse b₀).val (-s)) / 2
def E (i j : Cell) := tap linear both (Band.lag i j)

theorem both_good : Good both := by
  have H := good (pulse b₀)
  have E : both = (1/2:ℝ) • ((pulse b₀).val + (pulse b₀).val ∘ Neg.neg) := by
    funext s
    simp [both,div_eq_inv_mul]
  rw [E]
  exact (H.add (H.comp measurable_neg)).smul _

theorem val_eq (x y : ℝ) : (pairKernel b₀).val x y = both (x-y) * 1 := by
  simp only [pairKernel,Forms.strip,Array2.sym,block,fixed_val,one_mul,both,mul_one,neg_sub]
  rw [add_comm]

theorem pair_int : Finite (pairKernel b₀).val := by
  rw [show (pairKernel b₀).val = (fun x y ↦ both (x-y)*1) from funext fun _ ↦ funext fun _ ↦
    val_eq _ _]
  exact finite both_good (measurable_fst.sub measurable_snd) continuous_const

theorem pair_cell (i j : Cell) : (pairKernel b₀).operator.entry i j = E i j := by
  rw [rect_entry,rect_formula]
  rw [show (pairKernel b₀).val = (fun x y ↦ both (x-y)*1) from funext fun _ ↦ funext fun _ ↦
    val_eq _ _]
  rw [difference both_good continuous_const plain,one_mul,shift,E]

theorem pair_symm (i j : Cell) : E i j = E j i := by
  rw [← pair_cell,← pair_cell]
  exact Action.entry_swap ..

end Trace
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Trace.pair_cell
