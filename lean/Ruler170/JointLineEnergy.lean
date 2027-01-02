module

public import Ruler170.JointLagEnergy

/-! Aplicación del momento triangular a la derivada de la parte antidiagonal. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
noncomputable section


def majorEta (j k : ℝ) (z : ℝ × ℝ) := k*area z + j*swell z

theorem pair_square {d e j k t : ℝ} (p : 4*e^2 + d^2 ≤ j) (q : d^2 ≤ k) :
    (d*cosh t + e*(2*sinh t))^2 + (d*cosh t - e*(2*sinh t))^2 ≤
      2*(k + j*sinh t^2) := by
  have E := congrArg (fun z ↦ d^2*z) (cosh_sq_sub_sinh_sq t)
  linarith only [E,q,mul_le_mul_of_nonneg_right p (sq_nonneg (sinh t))]

variable {T : Table} {j k u : ℝ} {o : ℕ}

namespace Table.Checked

def anti (a : T.Checked 0 j k o u) : Array2 :=
  (weighted a.good.2 (fun z ↦ z.1+z.2) (fun z ↦ cosh (2*(z.1-z.2)))
    (by fun_prop) (by fun_prop)).add
  (weighted a.good.1 (fun z ↦ z.1+z.2) (fun z ↦ 2*sinh (2*(z.1-z.2)))
    (by fun_prop) (by fun_prop))

theorem anti_val (a : T.Checked 0 j k o u) {x y : ℝ} (p : x ∈ mesh) (q : y ∈ mesh) :
    a.anti.val x y = T.der (x+y)*cosh (2*(x-y)) + T.val (x+y)*(2*sinh (2*(x-y))) := by
  simp only [anti,Array2.add,weighted_eq _ _ _ _ _ p q]

theorem anti_energy (a : T.Checked 0 j k o u) {x y : ℝ} (p : x ∈ mesh) (q : y ∈ mesh) :
    a.anti.val x y ^ 2 + a.anti.val y x ^ 2 ≤ majorEta j k (x,y) + majorEta j k (y,x) := by
  have f : 2*(y-x) = -(2*(x-y)) := by ring
  rw [a.anti_val p q,a.anti_val q p,add_comm y x,f,cosh_neg,sinh_neg,mul_neg,mul_neg,← sub_eq_add_neg]
  by_cases h : x+y ≤ 1
  · have R : x+y ∈ Icc b₀ 1 := ⟨left_end.le.trans (add_le_add p.1 q.1),h⟩
    obtain ⟨d,e⟩ := a.energy (x+y) R
    rw [zero_add] at d
    simp only [majorEta,area,swell,triangle,indicator,mem_ofPred_eq,add_comm y x,h,
      ite_true,f,sinh_neg,neg_sq,mul_one,← two_mul]
    exact pair_square d e
  obtain ⟨v,w⟩ := Table.off a.ok (show x+y ∉ Icc b₀ 1 from fun t ↦ h t.2)
  simp only [majorEta,area,swell,triangle,indicator,mem_ofPred_eq,add_comm y x,h,ite_false,v,w]
  norm_num

theorem anti_bound (a : T.Checked 0 j k o u) (p : 0 ≤ j) (q : 0 ≤ k) :
    a.anti.hs ≤ k*0.313 + j*0.187 := by
  have P := area_int.const_mul k
  have Q := swell_int.const_mul j
  have J : IntegrableOn (majorEta j k) box plane := P.add Q
  apply (hs_mirror J (fun _ s _ t ↦ a.anti_energy s t)).trans
  unfold majorEta
  rw [integral_add P Q,integral_const_mul,integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left area_bound q)
    (mul_le_mul_of_nonneg_left swell_bound p)

end Table.Checked

theorem anti_top_hs : top_eta.anti.hs ≤ 2.60^2 :=
  (top_eta.anti_bound (by norm_num) (by norm_num)).trans (by norm_num)

theorem anti_bottom_hs : bottom_eta.anti.hs ≤ 2.82^2 :=
  (bottom_eta.anti_bound (by norm_num) (by norm_num)).trans (by norm_num)

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Table.Checked.anti_bound
#check @anti_top_hs
#check @anti_bottom_hs
#print axioms Table.Checked.anti_bound
#print axioms anti_top_hs
#print axioms anti_bottom_hs
