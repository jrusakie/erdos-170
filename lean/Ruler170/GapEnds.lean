module

public import Ruler170.GapSides

/-! Los extremos y el recorte de la solución se leen antes de elegir una ley. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

open Stationary Stationary.Solution Enclose

variable {a b : ℝ} {h w g : ℝ → ℝ} (S : Solution a b h w) (P : Variation a b h g)

theorem shape_last (β : ℝ) {x : ℝ} (hx : x ∈ Ioc (1-b) 1) :
    (basisOf S P β).shape.val x = 1/a - β/a^2 := by
  have H := S.1.piece
  have j : x ∈ Icc b 1 := ⟨by linarith only [hx.1,(axis_bounds S.1.start).2],hx.2⟩
  have e : a * h x + Stationary.corr h h x = 1 := S.1.eqn _ j
  have f := P.eqn _ j
  rw [far_zero H H hx.1,add_zero] at e
  rw [Stationary.linear,far_zero H P.piece hx.1,far_zero P.piece H hx.1,add_zero,add_zero] at f
  change h x + β*g x = _
  have l := S.1.atom_pos
  field_simp
  linear_combination a*e + β*(a*f - e)

theorem solution_ends (β : ℝ) : Ends (basisOf S P β) := by
  refine ⟨lt_of_lt_of_le (by norm_num) (axis_bounds S.1.start).1,?_,?_⟩
  · intro x hx
    change |x| < b at hx
    change S.extension.val x - β*(S.answerY P).val x = 0
    rw [S.extension_left x hx,(S.answerY_ok P).off _ (fun j ↦
      hx.not_ge (j.1.trans (le_abs_self x))),mul_zero,sub_zero]
  · intro x hx
    rw [shape_last S P β hx,shape_last S P β ⟨by linarith only [S.1.start_pos],le_rfl⟩]

theorem basis_ends (β : ℝ) : Ends (basis β) := by
  have E := verified_residuals.narrow.toTables
  obtain ⟨a,b,h,w,S⟩ := E.arc.solve
  obtain ⟨g,P⟩ := (E.variation S.1).exists
  rw [basis,basis_exists.choose_spec S P]
  exact solution_ends S P β

def Yinside := (responseCut b 1 (S.answerY P)).val

theorem adjust_inside (β : ℝ) :
    (innerX (basisOf S P β)).val = w - β • Yinside S P := by
  funext x
  change (responseCut b 1 (basisOf S P β).adjusted).val x =
    w x - β*(responseCut b 1 (S.answerY P)).val x
  by_cases f : x ∈ Icc b 1
  · rw [responseCut_at _ f,responseCut_at _ f]
    change S.extension.val x - β*(S.answerY P).val x = _
    rw [S.extension_on (S.1.start_pos.le.trans f.1) f.2]
  rw [responseCut_off _ f,responseCut_off _ f,S.2.1.off _ f,mul_zero,sub_zero]

theorem Y_eq {x : ℝ} (hx : x ≤ 1) : Yinside S P x = (S.answerY P).val x := by
  by_cases r : b ≤ x
  · exact responseCut_at _ ⟨r,hx⟩
  rw [Yinside,responseCut_off _ (fun k ↦ r k.1),(S.answerY_ok P).off _ (fun k ↦ r k.1)]

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.shape_last
#check @Gap.solution_ends
#check @Gap.basis_ends
#check @Gap.adjust_inside
#check @Gap.Y_eq
#print axioms Gap.shape_last
#print axioms Gap.solution_ends
#print axioms Gap.basis_ends
#print axioms Gap.adjust_inside
#print axioms Gap.Y_eq
