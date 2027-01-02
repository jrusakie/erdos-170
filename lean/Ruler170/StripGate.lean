module

public import Ruler170.StripAlternating

/-! Mayorante polinómico del precio espectral hasta 5/2 en la frecuencia relativa al cuadrado. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter Finset
open scoped Topology
namespace Strip

def eye (n : ℕ) (u : ℝ) :=
  ∑ i ∈ Finset.range n, (-1:ℝ)^i * ((3.8*u)^i / ((2*i).factorial:ℝ))

theorem eye_eq {a u : ℝ} (n : ℕ) (h : a^2 = 3.8*u) :
    partialSum 0 n a = eye n u := by
  simp only [partialSum,term,eye,Nat.add_zero,pow_mul,h]

theorem gate_max : cos (√0.95)^2 ≤ 0.316 := by
  have H := (alternate (n:=7) (j:=0) (s:=2*√0.95) (by decide)
    (by positivity) (by
      have K : √0.95 ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
      push_cast
      linarith)).1
  rw [eye_eq 7 (u:=1) (by rw [mul_pow,sq_sqrt (by norm_num)]; norm_num),trig,
    ite_eq_left rfl,cos_two_mul] at H
  have T : eye 7 1 ≤ -0.368 := by norm_num [eye,Finset.sum_range_succ,Nat.factorial]
  linarith only [H,T]

def shade (u : ℝ) := 0.316 - (1+eye 8 u)/2

theorem gate_low {D x : ℝ} (d : 0 < D) (h : D ≤ x) :
    0 ≤ gate D x := by
  have A : √0.95 ≤ π/2 := by
    have H := Real.sqrt_le_iff.mpr (show 0 ≤ (1:ℝ) ∧ (0.95:ℝ) ≤ 1^2 by norm_num)
    linarith only [H,pi_gt_three]
  have B : √0.95 ≤ min (√0.95*x/D) (π/2) :=
    le_min ((le_div_iff₀ d).mpr (mul_le_mul_of_nonneg_left h (by positivity))) A
  have C : min (√0.95*x/D) (π/2) ≤ π/2 := min_le_right _ _
  have E := cos_le_cos_of_nonneg_of_le_pi (sqrt_nonneg _) (by linarith only [C,pi_pos]) B
  exact sub_nonneg.mpr (pow_le_pow_left₀ (cos_nonneg_of_mem_Icc
    ⟨by linarith only [B,pi_pos,sqrt_nonneg (0.95:ℝ)],C⟩) E 2)

theorem gate_high (D x : ℝ) : gate D x ≤ 0.316 :=
  (sub_le_self _ (sq_nonneg _)).trans gate_max

theorem gate_shade {D x : ℝ} (d : 0 < D) (h : D ≤ x) (q : (x/D)^2 ≤ 2.5) :
    gate D x ≤ shade ((x/D)^2) := by
  have l := d.trans_le h
  have T : (2*(√0.95*x/D))^2 = 3.8*(x/D)^2 := by
    rw [mul_pow,div_pow,mul_pow,sq_sqrt (by norm_num),div_pow]
    ring
  have K : 0 ≤ 2*(√0.95*x/D) := by positivity
  have S : 2*(√0.95*x/D) ≤ 3.1 := by nlinarith only [K,T,q]
  have H := (alternate (j:=0) (n:=8) (by decide) K (by push_cast; linarith only [S])).1
  rw [eye_eq 8 T,trig,ite_eq_left rfl,cos_two_mul] at H
  rw [gate,min_eq_left (by linarith only [S,pi_gt_d6]),shade]
  linarith only [H,gate_max]

end Strip

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Strip.gate_low
#check @Ruler170.FinitePoly.Strip.gate_high
#check @Ruler170.FinitePoly.Strip.gate_shade
#print axioms Ruler170.FinitePoly.Strip.gate_low
#print axioms Ruler170.FinitePoly.Strip.gate_high
#print axioms Ruler170.FinitePoly.Strip.gate_shade
