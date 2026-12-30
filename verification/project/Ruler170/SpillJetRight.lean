module

public import Ruler170.SpillUnmixed

/-! Control por paneles desde b, conservando el coeficiente de la variación. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary

theorem right_line : Chord.check knot (27*10^43) 2011 (-161) 6 = true := by decide +kernel

theorem right_y : yData.check knot (27*10^43) ⟨-6000000,-3300000⟩ 3 = true := by
  decide +kernel

theorem middle_y : yData.check (27*10^43) (41*10^43) ⟨-3500000,1000000⟩ 3 = true := by
  decide +kernel

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem near_boxes {x : ℝ} (h : x ∈ Icc u.b 0.27) :
    2.011*x-0.16101 ≤ u.W.val x ∧ -6.001 ≤ u.Y.val x ∧ u.Y.val x ≤ -3.29 := by
  obtain ⟨w,S⟩ := d.stationary
  have P := d.variation
  have G : x ∈ Icc u.b 1 := ⟨h.1,h.2.trans (by norm_num)⟩
  have L := (S.freeze_info G).1
  have J : max b₀ x ∈ Icc (edge knot) (edge (27*10^43)) := by
    rw [knot_eq,show edge (27*10^43) = 0.27 by norm_num [edge,B]]
    exact ⟨L.1,max_le (by norm_num [b₀]) h.2⟩
  have E := Chord.cert right_line _ L J
  have T := from_box (Data.cert y_ok right_y _ L J)
  have Y := chosen_close S P x G
  change |(S.answerY P).val x - yData.val (max b₀ x)| ≤ 1e-13 at Y
  rw [exactSource_eq A Z S P] at d
  rw [d.first,d.second]
  change 2.011*x-0.16101 ≤ S.extension.val x ∧ -6.001 ≤ (S.answerY P).val x ∧
    (S.answerY P).val x ≤ -3.29
  rw [S.extension_on (S.1.start_pos.le.trans h.1) G.2]
  norm_num at E T
  refine ⟨?_,?_,?_⟩ <;> linarith only [E,T.1,T.2,abs_le.mp Y,abs_le.mp (S.w_close x G),le_max_right b₀ x]

theorem middle_abs {x : ℝ} (h : x ∈ Icc (0.27:ℝ) 0.41) :
    |u.Y.val x| ≤ 3.501 := by
  obtain ⟨w,S⟩ := d.stationary
  have P := d.variation
  have G : x ∈ Icc u.b 1 := ⟨by linarith only [h.1,(begin_bound d).2],h.2.trans (by norm_num)⟩
  have L := (S.freeze_info G).1
  have J : max b₀ x ∈ Icc (edge (27*10^43)) (edge (41*10^43)) := by
    rw [show edge (27*10^43) = 0.27 by norm_num [edge,B],
      show edge (41*10^43) = 0.41 by norm_num [edge,B]]
    exact ⟨h.1.trans (le_max_right _ _),max_le (by norm_num [b₀]) h.2⟩
  have T := from_box (Data.cert y_ok middle_y _ L J)
  have Y := chosen_close S P x G
  change |(S.answerY P).val x - yData.val (max b₀ x)| ≤ 1e-13 at Y
  rw [exactSource_eq A Z S P] at d
  rw [d.second,abs_le]
  norm_num at T
  change -3.501 ≤ (S.answerY P).val x ∧ (S.answerY P).val x ≤ 3.501
  constructor <;> linarith only [T.1,T.2,abs_le.mp Y]

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @near_boxes
#check @middle_abs
#print axioms right_line
#print axioms right_y
#print axioms middle_y
#print axioms near_boxes
#print axioms middle_abs
