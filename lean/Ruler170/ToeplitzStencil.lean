module

public import Ruler170.ToeplitzCorrelation

/-!
# Three-point stencil for the omitted-energy matrix

The signed lag avoids an indexing convention at the two ends of
the finite matrix.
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

def lag (i j : Cell) := ((i.val:ℝ) - (j.val:ℝ))*dx

def entry (i j : Cell) := dx/π^2 *
  (2*twin (lag i j) - twin (lag i j - dx) - twin (lag i j + dx))

theorem difference (a b c d : ℝ) :
    (∫ x, (pulse a x - pulse b x)*(pulse c x - pulse d x)) =
      (twin (a-c)-twin (a-d)) - (twin (b-c)-twin (b-d)) := by
  have E (z : ℝ) : Integrable fun x ↦ pulse z x * pulse c x - pulse z x * pulse d x :=
    (prod z c).sub (prod z d)
  simp only [sub_mul]
  simp only [mul_sub]
  rw [integral_sub (E a) (E b),
    integral_sub (prod a c) (prod a d),integral_sub (prod b c) (prod b d),
    correlation,correlation,correlation,correlation]

theorem gram (i j : Cell) :
    (dx/π)^2 * (∫ x, delta i x * delta j x) = entry i j := by
  simp only [delta,div_mul_div_comm,Real.mul_self_sqrt dx_pos.le,integral_div]
  rw [difference,entry,show edge i - edge j = lag i j by unfold edge lag; ring,
    show edge i - edge (j.val+1) = lag i j-dx by unfold edge lag; push_cast; ring,
    show edge (i.val+1) - edge j = lag i j+dx by unfold edge lag; push_cast; ring,
    show edge (i.val+1) - edge (j.val+1) = lag i j by unfold edge lag; push_cast; ring]
  have p := dx_pos
  have t := pi_pos
  field_simp
  ring

end Band
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Band.gram
