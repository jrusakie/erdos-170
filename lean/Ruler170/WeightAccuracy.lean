module

public import Ruler170.WeightCeiling

/-! The difference of the two Darboux sums telescopes.
No modulus of continuity of the free boundary is needed. -/

@[expose] public section
open Real MeasureTheory Set
open Finset (range)
noncomputable section
namespace Ruler170.Weights
open Stationary

variable {m A : ℕ} {a b : ℝ} {h : ℝ → ℝ} {v : ℕ → ℕ}
    (hm : 0 < m) (p : Candidate a b h) (r : Rounds m A v a h)

include p

theorem top_lt : h 1 < 2 := by
  have H := (abs_le.mp (p.close 1 (right_mem_Icc.mpr zero_le_one))).2
  norm_num [model] at H
  linarith

include hm

theorem left_sum : (∑ i ∈ range m, h (edge m i)) ≤ (∫ x, h x)*m := by
  have off : ∀ t, t ∉ Icc (0:ℝ) 1 → h t = 0 :=
    fun t e ↦ p.off t (fun H ↦ e ⟨p.start_pos.le.trans H.1,H.2⟩)
  rw [← div_le_iff₀ (by positivity : 0 < (m:ℝ)),Finset.sum_div,cells hm p.integrable off]
  refine Finset.sum_le_sum (fun i hi ↦ ?_)
  rw [← constant hm i]
  have sub := inside hm (Finset.mem_range.mp hi)
  apply setIntegral_mono_on (integrableOn_const (measure_ne_top_of_subset sub
    isCompact_Icc.measure_ne_top)) p.integrable.integrableOn measurableSet_Ioc
  intro t ht
  exact p.monotone (ht.1.le.trans (sub ht).2) (sub ht).2 ht.1.le

theorem right_sum : (∑ i ∈ range m, h (edge m (i+1))) < (∫ x, h x)*m + 2 := by
  have H := Finset.sum_range_sub (fun k ↦ h (edge m k)) m
  rw [Finset.sum_sub_distrib,last hm] at H
  linarith only [H,left_sum hm p,top_lt p,p.nonneg (edge m 0)]

include r

theorem Rounds.round_sum :
    ((∑ i ∈ range m, v i : ℕ):ℝ) ≤
      (∑ i ∈ range m, h (edge m (i+1)))*m + m := by
  rw [Nat.cast_sum,Finset.sum_mul]
  have H : (∑ _i ∈ range m, (1:ℝ)) = m := by simp
  refine le_trans ?_ (congrArg (fun x ↦ (∑ i ∈ range m, h (edge m (i+1))*m)+x) H).le
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i hi ↦ ?_)
  rw [r.tail i (Finset.mem_range.mp hi)]
  exact (Nat.ceil_lt_add_one (mul_nonneg (p.nonneg _) (by positivity))).le

theorem Rounds.tight :
    (total m A v:ℝ) / m^2 < mass a h + (h 1+1)/m + 1/(m:ℝ)^2 := by
  have H := Finset.sum_range_sub (fun k ↦ h (edge m k)) m
  rw [Finset.sum_sub_distrib,last hm] at H
  have u : (∑ i ∈ range m, h (edge m (i+1))) ≤ (∫ x, h x)*m + h 1 := by
    linarith only [H,left_sum hm p,p.nonneg (edge m 0)]
  have l : (A:ℝ) < a*m^2+1 := by
    rw [r.head]
    exact Nat.ceil_lt_add_one (mul_nonneg p.atom_pos.le (sq_nonneg _))
  have P : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [total,Nat.cast_add,mass,div_lt_iff₀ (by positivity : 0 < (m:ℝ)^2)]
  calc
    _ < a*m^2+1 + (((∫ x, h x)*m + h 1)*m + m) :=
      add_lt_add_of_lt_of_le l ((r.round_sum hm p).trans
        (add_le_add_left (mul_le_mul_of_nonneg_right u P.le) _))
    _ = _ := by field_simp; ring

theorem Rounds.accurate :
    (total m A v:ℝ) / m^2 < mass a h + 4/m := by
  have P : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have U : (h 1+1)/m ≤ 3/m :=
    div_le_div_of_nonneg_right (by linarith only [top_lt p]) (by positivity)
  have V : 1/(m:ℝ)^2 ≤ 1/m := by
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [P])
  have D : (3:ℝ)/m + 1/m = 4/m := by rw [← add_div]; norm_num
  exact (r.tight hm p).trans_le (by linarith only [U,V,D])

end Ruler170.Weights
#print axioms Ruler170.Weights.Rounds.tight
#print axioms Ruler170.Weights.Rounds.accurate
