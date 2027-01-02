module

public import Ruler170.LegSlabs

/-! Resto con signo de las dos series trigonométricas después de la zona creciente. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter Finset
open scoped Topology
namespace Strip

def trig (j : ℕ) (s : ℝ) := if j = 0 then cos s else sin s

def term (j : ℕ) (s : ℝ) (i : ℕ) := s^(2*i+j)/((2*i+j).factorial:ℝ)

def partialSum (j n : ℕ) (s : ℝ) := ∑ i ∈ range n, (-1:ℝ)^i * term j s i

theorem series {j : ℕ} (a : j ≤ 1) (s : ℝ) :
    HasSum (fun i ↦ (-1:ℝ)^i * term j s i) (trig j s) := by
  interval_cases j
  · simpa only [trig,term,ite_true,Nat.add_zero,← mul_div_assoc] using Real.hasSum_cos s
  simpa only [trig,term,show (1:ℕ) ≠ 0 by decide,ite_false,← mul_div_assoc] using Real.hasSum_sin s

theorem decreasing {j n : ℕ} {s : ℝ} (l : 0 ≤ s) (h : s ≤ 2*n+1) :
    Antitone (fun i ↦ term j s (i+n)) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  let k := 2*(i+n)+j
  have B : s ≤ (k:ℝ)+1 := by dsimp [k]; push_cast; linarith
  have C : s^2 ≤ ((k:ℝ)+2)*((k:ℝ)+1) := by
    rw [sq]
    exact mul_le_mul (by linarith only [B]) B l (by positivity)
  rw [term,term,show 2*(i.succ+n)+j = k+1+1 by unfold k; omega]
  change s^(k+1+1)/((k+1+1).factorial:ℝ) ≤ s^k/(k.factorial:ℝ)
  rw [Nat.factorial_succ,Nat.factorial_succ,show k+1+1=k+2 by omega,pow_add]
  push_cast
  have P : 0 < (k.factorial:ℝ) := by exact_mod_cast k.factorial_pos
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left C (pow_nonneg l k)]

theorem alternate {j n : ℕ} {s : ℝ} (a : j ≤ 1) (l : 0 ≤ s) (h : s ≤ 2*n+1) :
    0 ≤ (-1:ℝ)^n*(trig j s-partialSum j n s) ∧
    (-1:ℝ)^n*(trig j s-partialSum j n s) ≤ term j s n := by
  have H := ((hasSum_nat_add_iff' n).mpr (series a s)).mul_left ((-1:ℝ)^n)
  have R : HasSum (fun i ↦ (-1:ℝ)^i * term j s (i+n))
      ((-1:ℝ)^n*(trig j s-partialSum j n s)) := by
    refine H.congr_fun fun i ↦ ?_
    rw [pow_add]
    have K : ((-1:ℝ)^n)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
    linear_combination -((-1:ℝ)^i * term j s (i+n)) * K
  have A := decreasing (j := j) l h
  constructor
  · simpa only [mul_zero,Finset.range_zero,sum_empty] using A.alternating_series_le_tendsto
      R.tendsto_sum_nat 0
  simpa using A.tendsto_le_alternating_series R.tendsto_sum_nat 0

theorem error {j n : ℕ} {s : ℝ} (a : j ≤ 1) (l : 0 ≤ s) (h : s ≤ 2*n+1) :
    |trig j s-partialSum j n s| ≤ term j s n := by
  obtain ⟨A,B⟩ := alternate a l h
  rwa [← abs_of_nonneg A,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at B

end Strip

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Strip.alternate
#check @Ruler170.FinitePoly.Strip.error
#print axioms Ruler170.FinitePoly.Strip.alternate
#print axioms Ruler170.FinitePoly.Strip.error
