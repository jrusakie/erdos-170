module

public import Ruler170.SpillJetV

/-! Cota afín de la primera variación de la adjunta bajo el comienzo del soporte. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Jets.Rim
open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary

def responseTail := responseRowsE ++ responseRowsF ++ responseRowsG ++ responseRowsH ++ responseRowsI ++ responseRowsJ

theorem response_ok : job toresponseRowsD responseTail 85000 (-45000) 7500 = true := by decide +kernel

theorem response_test {t : ℝ} (h : t ∈ Ico 0.05 b₀) :
    |evalT responseRows (S*S) (1+t) + ((85000:ℤ)*t+(-45000:ℤ))/10000| ≤ ((7500:ℤ):ℝ)/10000 + (1e-60:ℝ) := by
  have E := yCaps.concat responseRowsA_scan (yCaps.concat responseRowsB_scan
    (yCaps.concat responseRowsC_scan responseRowsD_scan))
  simpa only [responseRows,responseTail,List.append_assoc] using estimate (by decide +kernel) E response_ok h

theorem response_past {t : ℝ} (h : t ∈ Ico 0.05 b₀) :
    |evalT responseRows (S*S) (1+t) -
      (symm yData.val seed.val t - symm dual.val slope.val t)| ≤ 1e-66 := by
  have P := response_error (h.2.le.trans (axis_one centre_mem))
  rw [← evalT_agree responseCode responseRows responseRows_test,adj,
    y_piece.off t (fun k ↦ h.2.not_ge k.1),v_piece.off t (fun k ↦ h.2.not_ge k.1),
    mul_zero,zero_add,sub_zero] at P
  exact P

theorem upper_var {t : ℝ} (h : t ∈ Ico 0.05 b₀) :
    3.75-8.5*t-1e-50 ≤ symm yData.val seed.val t - symm dual.val slope.val t ∧
    symm yData.val seed.val t - symm dual.val slope.val t ≤ 5.25-8.5*t+1e-50 := by
  have M := abs_le.mp (response_test h)
  norm_num at M
  constructor <;> linarith only [M,abs_le.mp (response_past h)]

end Ruler170.Jets.Rim
open Ruler170.Jets.Rim
#check @upper_var
#print axioms response_ok
#print axioms upper_var
