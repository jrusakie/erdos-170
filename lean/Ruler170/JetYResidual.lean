module

public import Ruler170.JetYChain

/-! Transferencia uniforme de la ecuación de respuesta, con los extremos cerrados. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary
noncomputable section

theorem responseRows_test : responseCode.test responseRows = true := by
  rw [responseCode,yNeg_eq,yPos_eq,yEnd_eq]
  exact responseRows_ok

private theorem combine_response {u v w d x y z r : ℝ}
    (i : |u-x| ≤ 6e-69) (j : |v-y| ≤ 6e-69)
    (k : |w-z| ≤ 1e-70) (l : |d-r| ≤ 1e-70) :
    |(u-v)+(a₀*w-d) - (a₀*z+x-r-y)| ≤ 1e-66 := by
  rw [show (u-v)+(a₀*w-d) - (a₀*z+x-r-y) =
    ((u-x)-(v-y))+(a₀*(w-z)-(d-r)) by ring]
  have e := mul_le_mul_of_nonneg_left k (abs_nonneg a₀)
  rw [← abs_mul] at e
  exact (abs_add_le ..).trans ((add_le_add
    ((abs_sub ..).trans (add_le_add i j))
    ((abs_sub ..).trans (add_le_add e l))).trans (by norm_num [a₀]))

theorem response_error {t : ℝ} (h : t ≤ 1) :
    |evalT responseCode.seq (S*S) (1+t) -
      (adj a₀ seed.val yData.val t - dual.val t - symm dual.val slope.val t)| ≤ 1e-66 := by
  have E : Integrable forward.val := by rw [seed_eq]; exact h_piece.integrable
  rw [response_eval h,← seed_eq,adj]
  exact combine_response (sumTerms_close y_good h_good y_piece E h)
    (sumTerms_close v_good p_good v_piece p_piece.integrable h)
    (aligned y_good h) (aligned v_good h)

theorem response_residual (t : ℝ) (h : t ∈ Icc b₀ 1) :
    |adj a₀ seed.val yData.val t - dual.val t - symm dual.val slope.val t| ≤ 2e-14 := by
  have ht : t ∈ Icc 0.160103 1 := ⟨centre_mem.1.trans h.1,h.2⟩
  have E := response_error h.2
  rw [← evalT_agree responseCode responseRows responseRows_test] at E
  apply responseRows_bounds.transfer ht E
  rw [Caps.at_shift,ite_eq_right (by linarith only [h.1] : ¬ t < b₀-0.000001),
    ite_eq_right h.1.not_gt]
  norm_num [yCaps]

end
end Ruler170.Jets
open Ruler170.Jets
#check response_residual
#print axioms responseRows_test
#print axioms response_error
#print axioms response_residual
