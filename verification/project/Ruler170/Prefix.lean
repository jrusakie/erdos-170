module

public import Ruler170.Frequency

/-!
# An unconditional check on the beginning of the integer series

At grid size 48 the coarse error of 3/t is just too large. Retaining
the original end correction forces the first rounding. This argument
does not inspect a single element of the space of compositions.
-/

@[expose] public section
open Ruler170 Harmonic SparseRulers SparseRulers.Reference
noncomputable section

namespace Ruler170.Harmonic

theorem lower : 1.56027794204 < rulerConstant := by
  have E := Leech.cost freq (by unfold freq; norm_num)
  rw [Erdos170.erdos170.answer, value_eq] at E
  have h : leech ≤ rulerConstant^2 := by
    unfold leech
    convert E using 1
    ring
  nlinarith only [bounds.1.trans_le h,one_le_rulerConstant]

theorem cut48 : 72 ≤ cut 48 := by
  obtain ⟨pos,_,upper⟩ := IntegerSeries.coefficient_bounds (by decide : 2 ≤ 48)
  have hc : 0 < count 48 := by
    by_contra! h
    rw [count_eq (by decide), Nat.eq_zero_of_le_zero h] at pos
    simp at pos
  have band48 : Real.sqrt ((2*(48:ℝ)-1)/48^3) ≤ 0.0294 :=
    Real.sqrt_le_iff.mpr (by norm_num)
  unfold cut
  refine le_min (by norm_num) ((threshold (by decide) hc).mpr ?_)
  push_cast at upper ⊢
  have b : 1.5 ≤ 1 / Real.sqrt (IntegerSeries.coefficient 48) := by
    linarith only [lower,upper,band48]
  rw [← mul_one_div]
  linarith only [b]

private theorem forced {n k : ℕ} (a : (k:ℝ)-1+5/8 ≤ 2^n * 1.56027794204)
    (b : 2^n * ((10001341:ℝ)/6400000)+5/8 < (k:ℝ)+1) : numerator n = k := by
  have lo := mul_lt_mul_of_pos_left lower (by positivity : 0 < (2:ℝ)^n)
  have hi := mul_le_mul_of_nonneg_left Example.upper (by positivity : 0 ≤ (2:ℝ)^n)
  obtain ⟨h₁,h₂⟩ := abs_sub_le_iff.mp (rounded n)
  have e : (k:ℝ) < (numerator n:ℝ)+1 := by linarith only [a,lo,h₂]
  have f : (numerator n:ℝ) < (k:ℝ)+1 := by linarith only [b,hi,h₁]
  exact Nat.le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast f))
    (Nat.le_of_lt_succ (by exact_mod_cast e))

theorem head : numerator 0 = 2 := by
  have hi := (cut_bounds (by decide : 2 ≤ 48)).1
  push_cast at hi
  have small : rulerConstant < 2.3 := by
    have H : IsRuler 6 {0,1,4,6} := by
      have h : ∀ d ∈ Finset.Icc 1 6, ∃ a ∈ ({0,1,4,6} : Finset ℕ),
          a + d ∈ ({0,1,4,6} : Finset ℕ) := by decide
      exact ⟨by decide,fun d hd he ↦ h d (Finset.mem_Icc.mpr ⟨hd,he⟩)⟩
    obtain ⟨μ,_,hf,hc⟩ := measure_of_ruler (by decide : 0 < 6) H
    apply (rulerConstant_le_mass μ hf).trans_lt (hc.trans_lt ?_)
    norm_num
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7),Real.sqrt_nonneg 7]
  have b : (cut 48:ℝ) < 120 := by linarith only [hi,small]
  have u : cut 48 < 120 := by exact_mod_cast b
  rw [numerator,show scale 0 = 48 from rfl]
  have l := cut48
  omega

theorem next : numerator 1 = 3 ∧ numerator 2 = 6 :=
  ⟨forced (by norm_num) (by norm_num),forced (by norm_num) (by norm_num)⟩

end Ruler170.Harmonic

namespace Erdos170

theorem erdos170.prefix :
    1.56027794204 < erdos170.answer ∧ erdos170.answer < 1.563 ∧
    ⌊100*erdos170.answer⌋ = 156 ∧
    numerator 0 = 2 ∧ digit 0 = -1 ∧ digit 1 = 0 := by
  rw [erdos170.answer,value_eq]
  refine ⟨lower,Example.upper.trans_lt (by norm_num),Int.floor_eq_iff.mpr ?_,Harmonic.head,?_,?_⟩
  · push_cast
    constructor <;> linarith only [lower,Example.upper]
  · rw [digit, Harmonic.head, Harmonic.next.1]
    norm_num
  · rw [digit, Harmonic.next.2, Harmonic.next.1]
    norm_num

end Erdos170
#print axioms Erdos170.erdos170.prefix
