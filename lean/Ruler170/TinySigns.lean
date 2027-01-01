module

public import Ruler170.TinyRimPaid

/-! Prueba completa del signo para la franja de varianzas pequeñas. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Ruler170.Affine.Spill
open Filter
open scoped Topology
open Strip
namespace Tiny

variable {L z : ℝ} (h : 358 ≤ L)
include h

theorem outer_sign (a : L+150 ≤ z) (b : Bool) : 0 ≤ balance b L z := by
  apply setIntegral_nonneg measurableSet_Icc
  intro x i
  have P := (f_tail (show 150 ≤ x by linarith only [a,i.1])).1
  have Q := (f_tail (show 150 ≤ z-x by linarith only [a,i.2])).1
  have B := tilted_range (by linarith : 0 < L) (by linarith : 0 ≤ z) i
  apply mul_nonneg (add_nonneg (mul_nonneg P Q) (sq_nonneg _))
  unfold paySide
  split <;> linarith only [B.1,B.2]

theorem raw_signs : Signs (raw L) (tilt L) L := by
  intro z i
  apply signs_of_balance i.1 i.2
  rcases le_total z (L-40) with a|a
  · exact inner_sign h i.1 a
  rcases le_total z (L+150) with d|d
  · exact rim_sign h a d
  exact outer_sign h d

theorem plain_nn (u : 0 ≤ z) (v : z ≤ 2*L) : 0 ≤ kernel (raw L) 0 z := by
  obtain ⟨A,B⟩ := raw_signs h z ⟨u,v⟩
  linarith only [A,B]

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.raw_signs
#check @Ruler170.FinitePoly.Tiny.plain_nn
#print axioms Ruler170.FinitePoly.Tiny.raw_signs
#print axioms Ruler170.FinitePoly.Tiny.plain_nn
