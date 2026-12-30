module

public import Ruler170.SpillJet

/-! Minorante lineal del término de orden cero antes de b₀. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Jets.Rim
open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary

def adjointTail := adjointRowsE ++ adjointRowsF ++ adjointRowsG ++ adjointRowsH ++ adjointRowsI ++ adjointRowsJ

theorem adjoint_ok : job toadjointRowsD adjointTail 12100 (-940) 1000 = true := by decide +kernel

theorem adjoint_test {t : ℝ} (h : t ∈ Ico 0.05 b₀) :
    |evalT adjointRows (S*S) (1+t) + ((12100:ℤ)*t+(-940:ℤ))/10000| ≤ ((1000:ℤ):ℝ)/10000 + (1e-60:ℝ) := by
  have E := vCaps.concat adjointRowsA_scan (vCaps.concat adjointRowsB_scan
    (vCaps.concat adjointRowsC_scan adjointRowsD_scan))
  simpa only [adjointRows,adjointTail,List.append_assoc] using estimate (by decide +kernel) E adjoint_ok h

theorem adjoint_past {t : ℝ} (h : t ∈ Ico 0.05 b₀) :
    |evalT adjointRows (S*S) (1+t) -
      (a₀*dual.val b₀ + symm dual.val seed.val t - 1)| ≤ 1e-66 := by
  have H : t ≤ 1 := h.2.le.trans (axis_one centre_mem)
  rw [evalT_agree adjointCode adjointRows adjointRows_test]
  change |evalT ((mix (source dual true false) hPos ++
    shift B (crop B (mix (source dual false false) hPos))) ++
    (scale cA (frozen (source dual false true) vLevel) ++ [(0,[-(S*S)])])) (S*S) (1+t) - _| ≤ _
  rw [evalT_add,evalT_add,evalT_add,evalT_cropped _ _ H,evalT_cA,
    evalT_offset (by linarith only [h.1] : 0 ≤ 1+t),← hPos_eq,
    frozen_left v_good.valid vLevel_eq (by linarith only [h.1]) h.2,← seed_eq]
  have C : Integrable forward.val := by rw [seed_eq]; exact h_piece.integrable
  have E := sumTerms_close v_good h_good v_piece C H
  unfold sumTerms at E
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp E]

theorem minorant {t : ℝ} (h : t ∈ Ico 0.05 b₀) :
    1.21*t-0.09256 ≤ 1 - symm dual.val seed.val t := by
  have C : 0.10146 ≤ a₀ * dual.val b₀ := by
    rw [level_value v_good.valid vLevel_eq]
    norm_num [vLevel,S,a₀]
  have M := (abs_le.mp (adjoint_test h)).2
  norm_num at M
  linarith only [M,C,(abs_le.mp (adjoint_past h)).1]

end Ruler170.Jets.Rim
open Ruler170.Jets.Rim
#check @minorant
#print axioms adjoint_ok
#print axioms minorant
