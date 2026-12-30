module

public import Ruler170.TentMeasure
public import IntegerSeries

/-!
# Simultaneous one-sided control of all integer correlations

The budget is used in full. At any lag there are two mixed terms,
each controlled by the interval discrepancy, and one error product.
The same rounded vector works for every lag in the required range.
-/

@[expose] public section
open Finset MeasureTheory SparseRulers
open Set hiding Ico
noncomputable section

namespace Ruler170.Balanced

theorem products {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i) (N d : ℕ) :
    -(N:ℝ) ≤ ∑ i ∈ range N, err z i * err z (i+d) := by
  calc
    _ = ∑ _i ∈ range N, (-1:ℝ) := by simp
    _ ≤ _ := sum_le_sum fun i _ => by
      have H : |err z i * err z (i+d)| ≤ 1 := by
        rw [abs_mul]
        simpa using mul_le_mul (single hz i) (single hz (i+d)) (abs_nonneg _) zero_le_one
      exact (abs_le.mp H).1

theorem expand (f : ℕ → ℝ) (u : ℝ) (N d : ℕ) :
    let z i := u*f i
    (∑ i ∈ range N, (rounded z i:ℝ) * rounded z (i+d)) =
      u^2*(∑ i ∈ range N, f i*f (i+d)) +
      u*(∑ i ∈ range N, err z i*f (i+d)) +
      u*(∑ i ∈ range N, err z (i+d)*f i) +
      (∑ i ∈ range N, err z i * err z (i+d)) := by
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold err
  ring

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem lag_lower (hf : Feasible μ) {s t d : ℕ} (ht : 2 ≤ t) (hst : t ≤ s)
    (hd : d+t ≤ s+1) {u : ℝ} (hu : 0 ≤ u) :
    let z i := u*w μ s t i
    u^2*(((t:ℝ)^2-3/2)/s) - 2*u*μ.real univ - ((s:ℝ)+t) ≤
      ∑ i ∈ range (s+t-d), (rounded z i:ℝ) * rounded z (i+d) := by
  let z i := u*w μ s t i
  have hz (i : ℕ) : 0 ≤ z i := mul_nonneg hu (w_nonneg ..)
  let N := s+t-d
  have h₁ := w_error (μ := μ) hz s t N 0 d
  have h₂ := w_error (μ := μ) hz s t N d 0
  simp only [add_zero] at h₁ h₂
  have h₃ : (N:ℝ) ≤ (s:ℝ)+t := by exact_mod_cast (show N ≤ s+t from Nat.sub_le ..)
  change _ ≤ ∑ i ∈ range N, (rounded z i:ℝ) * rounded z (i+d)
  rw [expand (w μ s t) u N d]
  linarith only [mul_le_mul_of_nonneg_left (w_lag hf ht hst hd) (sq_nonneg u),
    mul_le_mul_of_nonneg_left h₁ hu,mul_le_mul_of_nonneg_left h₂ hu,h₃,products hz N d]

theorem vector (hf : Feasible μ) {s t m k K : ℕ} (ht : 2 ≤ t) (hst : t ≤ s)
    (hm : s+t = m) (hk : k+t ≤ s+1) {u : ℝ} (hu : 0 ≤ u)
    (hK : u*((t:ℝ)*μ.real univ) = K) :
    ∃ a ∈ piAntidiag (univ : Finset (Fin m)) K, ∀ d ≤ k,
      u^2*(((t:ℝ)^2-3/2)/s) - 2*u*μ.real univ - (m:ℝ) ≤ ((IntegerSeries.row a d : ℕ) : ℝ) := by
  classical
  subst m
  let z i := u*w μ s t i
  let a (i : Fin (s+t)) := rounded z i
  refine ⟨a,?_,?_⟩
  · simp only [mem_piAntidiag,Finset.mem_univ,imp_true_iff,and_true,a]
    rw [Fin.sum_univ_eq_sum_range (rounded z)]
    apply exact_mass (z := z) (fun i => mul_nonneg hu (w_nonneg ..))
    unfold z
    rwa [← mul_sum,w_mass (by omega : 0 < s)]
  intro d hd
  rw [IntegerSeries.row,Nat.cast_sum,Nat.cast_add]
  simp only [a,Nat.cast_mul,IntegerSeries.low,IntegerSeries.high]
  rw [Fin.sum_univ_eq_sum_range (fun i => (rounded z i:ℝ) * rounded z (i+d))]
  exact lag_lower hf ht hst (by omega : d+t ≤ s+1) hu

theorem maximum (hf : Feasible μ) {s t m k K : ℕ} (ht : 2 ≤ t) (hst : t ≤ s)
    (hm : s+t = m) (hk : k+t ≤ s+1) {u : ℝ} (hu : 0 ≤ u)
    (hK : u*((t:ℝ)*μ.real univ) = K) :
    u^2*(((t:ℝ)^2-3/2)/s) - 2*u*μ.real univ - (m:ℝ) ≤ (IntegerSeries.best m k K : ℝ) := by
  classical
  obtain ⟨a,ha,H⟩ := vector hf ht hst hm hk hu hK
  obtain ⟨d,hd,he⟩ := exists_mem_eq_inf' (s := range (k+1)) nonempty_range_add_one
    (IntegerSeries.row a)
  have he' : IntegerSeries.row a d ≤ IntegerSeries.best m k K :=
    he ▸ (le_sup (f := IntegerSeries.score k) ha)
  exact (H d (Nat.le_of_lt_succ (mem_range.mp hd))).trans (Nat.cast_le.mpr he')

end Ruler170.Balanced
#print axioms Ruler170.Balanced.maximum
