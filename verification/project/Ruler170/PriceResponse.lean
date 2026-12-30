module

public import Ruler170.PriceSlope

/-! Integral ponderada de la respuesta en la tabla y en la prolongación causal. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Wide

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem y_compare {x : ℝ} (h : x ∈ Icc (0.4:ℝ) 1) :
    |u.Y.val x - yData.val x| ≤ 1e-13 := by
  obtain ⟨w,S⟩ := d.stationary
  have P := d.variation
  have G : x ∈ Icc u.b 1 := ⟨by linarith only [h.1,(begin_bound d).2],h.2⟩
  have q := chosen_close S P x G
  rw [max_eq_right (show b₀ ≤ x from le_trans (by norm_num [b₀]) h.1)] at q
  rw [exactSource_eq A Z S P] at d
  rw [d.second]
  exact q

theorem response_price : 4 * flux u.Y (-4) 1.16 ≤ 13.2 := by
  have a : Boxed u.Y 0 0.16 0 := by
    intro x h
    rw [(y_bounds d).left x (by linarith only [h.2,(begin_bound d).1]),abs_zero]
  have b : Boxed u.Y 0.16 0.27 6.001 := by
    intro x h
    rcases lt_or_ge x u.b with l|l
    · rw [(y_bounds d).left x l,abs_zero]
      norm_num
    obtain ⟨_,m,n⟩ := near_boxes d ⟨l,h.2⟩
    exact abs_le.mpr ⟨m,n.trans (by norm_num)⟩
  have c : Boxed u.Y 0.27 0.4 3.501 := fun _ h ↦ middle_abs d ⟨h.1,h.2.trans (by norm_num)⟩
  have e : Boxed u.Y 0.4 0.5 3.01 := by
    intro x h
    have H := y_boxes.second x ⟨le_trans (by norm_num) h.1,h.2⟩
    have C := y_compare d ⟨h.1,h.2.trans (by norm_num)⟩
    rw [abs_le]
    constructor <;> linarith only [H.1,H.2,abs_le.mp C]
  have f : Boxed u.Y 0.5 0.6 4.91 := by
    intro x h
    have H := y_boxes.third x h
    have C := y_compare d ⟨le_trans (by norm_num) h.1,h.2.trans (by norm_num)⟩
    rw [abs_le]
    constructor <;> linarith only [H.1,H.2,abs_le.mp C]
  have g : Boxed u.Y 0.6 0.85 5.41 := by
    intro x h
    have C := y_compare d ⟨le_trans (by norm_num) h.1,h.2.trans (by norm_num)⟩
    rw [abs_le]
    rcases le_total x 0.8 with l|l
    · have H := y_boxes.fourth x ⟨h.1,l⟩
      constructor <;> linarith only [H.1,H.2,abs_le.mp C]
    have H := y_boxes.fifth x ⟨l,h.2.trans (by norm_num)⟩
    constructor <;> linarith only [H.1,H.2,abs_le.mp C]
  have i : Boxed u.Y 0.85 1 4.51 := by
    intro x h
    have C := y_compare d ⟨le_trans (by norm_num) h.1,h.2⟩
    rw [abs_le]
    rcases le_total x 0.9 with l|l
    · have H := y_boxes.fifth x ⟨le_trans (by norm_num) h.1,l⟩
      constructor <;> linarith only [H.1,H.2,abs_le.mp C]
    have H := y_boxes.sixth x ⟨l,h.2⟩
    constructor <;> linarith only [H.1,H.2,abs_le.mp C]
  have j : Boxed u.Y 1 1.16 9 :=
    fun x h ↦ (y_bounds d).tail x ⟨h.1,h.2.trans (by norm_num)⟩
  linarith only [flux_zero u.Y (-4),decay br0 br1600 (by norm_num) a,
    decay br1600 br2700 (by norm_num) b,decay br2700 br4000 (by norm_num) c,
    decay br4000 br5000 (by norm_num) e,decay br5000 br6000 (by norm_num) f,
    decay br6000 br8500 (by norm_num) g,decay br8500 br10000 (by norm_num) i,
    decay br10000 br11600 (by norm_num) j]

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.response_price
#print axioms Wide.response_price
