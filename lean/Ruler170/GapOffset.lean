module

public import Ruler170.GapBeyond

/-! Cancelación de la constante total de la primitiva en las diferencias de R. -/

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

def offset (u : Front) : ℝ := u.adjusted.val u.b * ∫ y, u.shape.val y

theorem offset_eq (u : Front) (t : ℝ) :
    (R u).val t + offset u = (D u).val t + u.adjusted.val u.b *
      ∫ x in Iio (u.b+t), u.shape.val x := by
  have E := integral_add_compl (measurableSet_Ici (a := u.b+t)) (ref_piece u).integrable
  rw [compl_Ici] at E
  rw [remove_step,offset,← E]
  ring

def centered (β t : ℝ) := fixedR β t + offset (basis β)

theorem centered_left (β : ℝ) {t : ℝ} (ht : t ≤ 0) : centered β t = fixedD β t := by
  let u := basis β
  have z : ∫ x in Iio (u.b+t), u.shape.val x = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    exact (ref_piece u).off _ (fun j ↦ by linarith only [j.1,ht,mem_Iio.mp hx])
  rw [centered,fixedR,offset_eq,z,mul_zero,add_zero]
  rfl

theorem centered_eq (β t : ℝ) :
    centered β t = fixedD β t + (w b - β * Yinside S P b) *
      ∫ x in Iio (b+t), h x + β*g x := by
  rw [centered,fixedR,offset_eq,fixedD,basis,basis_exists.choose_spec S P]
  have e := congrFun (adjust_inside S P β) b
  change (responseCut b 1 (basisOf S P β).adjusted).val b = _ at e
  rw [responseCut_at _ (show b ∈ Icc b 1 from
    ⟨le_rfl,by linarith only [(axis_bounds S.1.start).2]⟩)] at e
  change (basisOf S P β).adjusted.val b = w b - β*Yinside S P b at e
  rw [show (basisOf S P β).b = b from rfl]
  rw [e]
  rfl

theorem descent_offset {f : ℝ → ℝ} {e c : ℝ} (z : Descent (fun t ↦ f t + c) e) :
    Descent f e := by
  intro t ht s hs
  have j := z t ht s hs
  dsimp only at j
  linarith only [j]

theorem curves_offset {f g : ℝ → ℝ} {c : ℝ} (z : Curves f (fun t ↦ g t + c)) :
    Curves f g := ⟨z.1,descent_offset z.2⟩

theorem centered_three (a : Curves (fixedD (-0.004679)) (centered (-0.004679)))
    (d : Curves (mid fixedD (-0.004679) 0.006212) (mid centered (-0.004679) 0.006212))
    (e : Curves (fixedD 0.006212) (centered 0.006212)) : Three := by
  refine ⟨curves_offset (g := fixedR _) (c := offset _) a,?_,
    curves_offset (g := fixedR _) (c := offset _) e⟩
  have E (l r : ℝ) : mid centered l r = fun t ↦ mid fixedR l r t +
      (2*offset (basis ((l+r)/2)) - (offset (basis l)+offset (basis r))/2) := by
    funext t
    unfold mid centered
    ring
  rw [E] at d
  exact curves_offset d

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.offset_eq
#check @Gap.centered_left
#check @Gap.centered_eq
#check @Gap.centered_three
#print axioms Gap.offset_eq
#print axioms Gap.centered_left
#print axioms Gap.centered_eq
#print axioms Gap.centered_three
