module

public import Ruler170.TinyAverage

/-! Pérdida de inclinación y tratamiento común de las dos desigualdades. -/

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

variable {L z x : ℝ}

theorem middle_pos (L z : ℝ) : 0 < middle L z := exp_pos _

theorem half_sinh (p : 0 < L) (i : |x| ≤ L) :
    |sinh (tilt L*x/2)| ≤ 1.01*(0.11/L)*|x| := by
  have E : |tilt L*x/2| = 0.11/L*|x| := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul,abs_of_pos (tilt_pos p),tilt]
    ring
  have H := mul_le_mul_of_nonneg_left i (show 0 ≤ 0.11/L by positivity)
  rw [div_mul_cancel₀ _ p.ne'] at H
  refine (sinh_bound (show |tilt L*x/2| ≤ 0.13 by rw [E];linarith only [H])).trans_eq ?_
  rw [E]
  ring

theorem avg_near (p : 0 < L) (u : 0 ≤ z) (i : x ∈ Icc (z-L) L) :
    |chord L z - avg (tilt L) z x| ≤
      middle L z * (0.025/L^2) * (|x| * |z-x|) := by
  have A := half_sinh p (abs_le.mpr (show -L ≤ x ∧ x ≤ L from
    ⟨by linarith only [i.1,u],i.2⟩))
  have B := half_sinh p (abs_le.mpr (show -L ≤ z-x ∧ z-x ≤ L from
    ⟨by linarith only [i.2,u],by linarith only [i.1]⟩))
  rw [chord,avg_drop,abs_mul,abs_mul,
    abs_of_pos (show 0 < 2*exp (tilt L*z/2) by positivity),mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul A B (abs_nonneg _) (by positivity))
    (by positivity : 0 ≤ 2*exp (tilt L*z/2))).trans ?_
  have S : 2*(1.01*(0.11/L))^2 ≤ 0.025/L^2 := by field_simp;norm_num
  have K := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right S
    (mul_nonneg (abs_nonneg x) (abs_nonneg (z-x)))) (middle_pos L z).le
  unfold middle at K ⊢
  linarith only [K]

def paySide (up : Bool) (x : ℝ) := if up then 1.3-x else x

theorem side_cont (up : Bool) : Continuous (paySide up) := by
  unfold paySide
  split <;> fun_prop

theorem side_gap (up : Bool) (a b : ℝ) : |paySide up a - paySide up b| = |a-b| := by
  unfold paySide
  split
  · rw [show 1.3-a-(1.3-b) = b-a by ring,abs_sub_comm]
  rfl

def balance (up : Bool) (L z : ℝ) :=
  ∫ x in Icc (z-L) L, mix L z x * paySide up (avg (tilt L) z x)

theorem signs_of_balance (u : 0 ≤ z) (v : z ≤ 2*L) (h : ∀ b, 0 ≤ balance b L z) :
    0 ≤ kernel (raw L) (tilt L) z ∧ kernel (raw L) (tilt L) z ≤ 1.3*kernel (raw L) 0 z := by
  have E : kernel (raw L) 0 z = ∫ x in Icc (z-L) L, mix L z x := by
    rw [overlap_eq u]
    simp
  rw [kernel_avg u v,E]
  refine ⟨h false,?_⟩
  have K := h true
  simp only [balance,paySide,ite_true,mul_sub] at K
  rw [integral_sub (f:=fun x ↦ mix L z x * 1.3) (g:=fun x ↦ mix L z x * avg (tilt L) z x)
    ((mix_cont L z).mul continuous_const).integrableOn_Icc
    ((mix_cont L z).mul (avg_cont _ _)).integrableOn_Icc,integral_mul_const,mul_comm _ (1.3:ℝ)] at K
  exact sub_nonneg.mp K

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.avg_near
#check @Ruler170.FinitePoly.Tiny.signs_of_balance
#print axioms Ruler170.FinitePoly.Tiny.avg_near
#print axioms Ruler170.FinitePoly.Tiny.signs_of_balance
