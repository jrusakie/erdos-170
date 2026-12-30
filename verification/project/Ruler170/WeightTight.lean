module

public import Ruler170.WeightSeries

/-!
# A sharper remainder from the support condition

From dimension 7 on the first rounding costs nothing.
Its allowance absorbs the entire rounding of the atom.
-/

@[expose] public section
open Real MeasureTheory Set
open Finset (range)
noncomputable section
namespace Ruler170.Weights
open Stationary

variable {m A : ℕ} {a b : ℝ} {h : ℝ → ℝ} {v : ℕ → ℕ}
    (p : Candidate a b h) (r : Rounds m A v a h)

include p r in
theorem Rounds.saved (H : 7 ≤ m) :
    ((∑ i ∈ range m, v i : ℕ):ℝ) + 1 ≤
      (∑ i ∈ range m, h (edge m (i+1)))*m + m := by
  have hm : 0 < m := by omega
  have z : h (edge m (0+1)) = 0 := by
    refine p.off _ (fun e ↦ ?_)
    have d : edge m (0+1) < 0.160103 := by
      rw [edge,div_lt_iff₀ (by positivity : 0 < (m:ℝ))]
      have l : (7:ℝ) ≤ m := by exact_mod_cast H
      push_cast
      linarith
    exact (d.trans_le (axis_bounds p.start).1).not_ge e.1
  have C : (∑ i ∈ range m, if i = 0 then (1:ℝ) else 0) = 1 := by
    simp [Finset.mem_range, hm]
  have E : (∑ _i ∈ range m, (1:ℝ)) = m := by simp
  rw [Nat.cast_sum,Finset.sum_mul]
  have S :
      (∑ i ∈ range m, ((v i:ℝ) + if i = 0 then (1:ℝ) else 0)) ≤
      ∑ i ∈ range m, (h (edge m (i+1))*m + 1) := by
    refine Finset.sum_le_sum (fun i hi ↦ ?_)
    rw [r.tail i (Finset.mem_range.mp hi)]
    by_cases e : i = 0
    · subst i
      rw [z]
      simp
    rw [ite_eq_right e,add_zero]
    exact (Nat.ceil_lt_add_one (mul_nonneg (p.nonneg _) (by positivity))).le
  rwa [Finset.sum_add_distrib,Finset.sum_add_distrib,C,E] at S

include p r in
theorem Rounds.improved (H : 7 ≤ m) :
    (total m A v:ℝ) / m^2 < mass a h + (h 1+1)/m := by
  have hm : 0 < m := by omega
  have R := Finset.sum_range_sub (fun k ↦ h (edge m k)) m
  rw [Finset.sum_sub_distrib,last hm] at R
  have u : (∑ i ∈ range m, h (edge m (i+1))) ≤ (∫ x, h x)*m + h 1 := by
    linarith only [R,left_sum hm p,p.nonneg (edge m 0)]
  have l : (A:ℝ) < a*m^2+1 := by
    rw [r.head]
    exact Nat.ceil_lt_add_one (mul_nonneg p.atom_pos.le (sq_nonneg _))
  have P : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [total,Nat.cast_add,mass,div_lt_iff₀ (by positivity : 0 < (m:ℝ)^2)]
  calc
    _ < a*m^2 + (((∫ x, h x)*m + h 1)*m + m) := by
      linarith only [l,r.saved p H,mul_le_mul_of_nonneg_right u P.le]
    _ = _ := by field_simp; ring

theorem six : minimum 6 ≤ 68 := by
  have t : Valid 3 5 (fun i ↦ if i = 2 then 6 else 3) := by decide
  have b : minimum 3 ≤ 17 := t.minimum_le.trans (by decide)
  exact (minimum_double (show 0 < 3 by decide)).trans (Nat.mul_le_mul_left 4 b)

theorem modest {c : ℝ} (hc : 3/2 < c) (hm : 0 < m) (H : m ≤ 6) :
    (fraction m:ℝ) < c + (13/5)/m := by
  rw [fraction,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_natCast]
  rcases eq_or_lt_of_le H with e|e
  · subst m
    have B : (minimum 6:ℝ) ≤ 68 := by exact_mod_cast six
    push_cast
    linarith
  have P : 0 < (m:ℝ) := by positivity
  have U : (minimum m:ℝ)/m^2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity : 0 < (m:ℝ)^2)]
    exact_mod_cast cap m
  have L : (m:ℝ) ≤ 5 := by exact_mod_cast (show m ≤ 5 by omega)
  have D : (1:ℝ)/2 < (13/5)/m := by rw [lt_div_iff₀ P]; linarith
  linarith only [U,D,hc]

include p in
theorem improved (top : h 1 ≤ 1.6) (hc : 3/2 < mass a h) (hm : 0 < m) :
    (fraction m:ℝ) < mass a h + (13/5)/m := by
  by_cases H : 7 ≤ m
  · let A := ⌈a*m^2⌉₊
    let v (i : ℕ) := ⌈h (edge m (i+1))*m⌉₊
    have R : Rounds m A v a h := ⟨rfl,fun _ _ ↦ rfl⟩
    have U : (fraction m:ℝ) ≤ (total m A v:ℝ)/m^2 := by
      rw [fraction,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_natCast]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (R.valid hm p).minimum_le)
        (sq_nonneg _)
    exact (U.trans_lt (R.improved p H)).trans_le
      (add_le_add_right (div_le_div_of_nonneg_right (by linarith only [top]) (by positivity)) _)
  exact modest hc hm (by omega)

end Ruler170.Weights
#print axioms Ruler170.Weights.six
#print axioms Ruler170.Weights.improved
