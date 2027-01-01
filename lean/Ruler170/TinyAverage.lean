module

public import Ruler170.TinyExp

/-! Cotas del peso medio en el interior y en el borde del intervalo. -/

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

def tilt (L : ℝ) := 0.22/L
def middle (L z : ℝ) := exp (tilt L*z/2)
def chord (L z : ℝ) := (1+exp (tilt L*z))/2

variable {L z x : ℝ}

theorem tilt_pos (p : 0 < L) : 0 < tilt L := by unfold tilt;positivity
theorem tilt_width (p : 0 < L) : tilt L * L = 0.22 := div_mul_cancel₀ _ p.ne'

theorem avg_ge (L z x : ℝ) : middle L z ≤ avg (tilt L) z x := by
  rw [avg_eq,middle]
  exact le_mul_of_one_le_right (exp_pos _).le (one_le_cosh _)

theorem tilted_range (p : 0 < L) (u : 0 ≤ z) (i : x ∈ Icc (z-L) L) :
    1 ≤ avg (tilt L) z x ∧ avg (tilt L) z x ≤ 1.25 := by
  have K := tilt_pos p
  have E (y : ℝ) (h : y ≤ L) : exp (tilt L*y) ≤ 1.25 :=
    (exp_le_exp.mpr ((mul_le_mul_of_nonneg_left h K.le).trans_eq (tilt_width p))).trans exp_22
  refine ⟨le_trans (one_le_exp_iff.mpr (by positivity)) (avg_ge L z x),?_⟩
  rw [avg]
  linarith only [E _ i.2,E (z-x) (by linarith only [i.1])]

theorem avg_inside (p : 0 < L) (d : z ≤ L) (i : x ∈ Icc (z-L) L) :
    avg (tilt L) z x ≤ 1.125 := by
  have K := tilt_pos p
  have H : avg (tilt L) z x ≤ avg (tilt L) z L := by
    rw [avg_eq,avg_eq]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [cosh_le_cosh,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨by linarith only [i.1,le_abs_self (L-z/2)],by linarith only [i.2,le_abs_self (L-z/2)]⟩)
      (abs_nonneg _)
  apply H.trans
  rw [avg,tilt_width p]
  linarith only [exp_22,exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
    K.le (sub_nonpos.mpr d))]

theorem bounds_inner (p : 0 < L) (u : 0 ≤ z) (d : z ≤ L) :
    1 ≤ chord L z ∧ chord L z ≤ 1+0.125*(z/L) ∧ middle L z ≤ 1+0.12*(z/L) := by
  have h : z/L ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg u p.le,(div_le_iff₀ p).mpr (by simpa)⟩
  unfold chord middle tilt
  rw [show 0.22/L*z = 0.22*(z/L) by ring,show 0.22*(z/L)/2 = 0.11*(z/L) by ring]
  exact ⟨by linarith only [one_le_exp_iff.mpr (show 0 ≤ 0.22*(z/L) by positivity)],
    by linarith only [exp_line h (show exp 0.22 ≤ 1+0.25 by linarith only [exp_22])],
    exp_line h (by linarith only [exp_11])⟩

theorem bounds_rim (h : 358 ≤ L) (lo : L-40 ≤ z) (hi : z ≤ L+150)
    (i : x ∈ Icc (z-L) L) :
    middle L z ≤ 1.18 ∧ avg (tilt L) z x ≤ middle L z * 1.01 := by
  have p : 0 < L := by linarith
  have A : tilt L*z/2 ≤ 0.16 := by
    unfold tilt
    field_simp
    linarith
  refine ⟨(exp_le_exp.mpr A).trans exp_16,?_⟩
  rw [avg_eq,middle]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply cosh_bound
  rw [abs_mul,abs_of_pos (tilt_pos p)]
  refine (mul_le_mul_of_nonneg_left (show |x-z/2| ≤ L-z/2 from abs_le.mpr
    ⟨by linarith only [i.1],by linarith only [i.2]⟩) (tilt_pos p).le).trans ?_
  unfold tilt
  field_simp
  linarith

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.avg_inside
#check @Ruler170.FinitePoly.Tiny.bounds_inner
#check @Ruler170.FinitePoly.Tiny.bounds_rim
#print axioms Ruler170.FinitePoly.Tiny.avg_inside
#print axioms Ruler170.FinitePoly.Tiny.bounds_inner
#print axioms Ruler170.FinitePoly.Tiny.bounds_rim
