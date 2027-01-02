module

public import Ruler170.CorrelatedRound
public import Ruler170.Bounds

/-!
# A quadratic improvement on one side of the finite grid estimate

The integer optimization and its normalization are unchanged. The new
bound applies to every feasible measure. Passing to the infimum does
not require the existence of an optimizer.
-/

@[expose] public section
open MeasureTheory SparseRulers SparseRulers.Reference
noncomputable section

namespace Ruler170.Balanced

private theorem scale_bound {t M B : ℝ} (ht : 2 ≤ t) (hM : 0 < M)
    (h : (t^3/M)^2 * ((t^2-3/2)/(t^3-t)) - 2*(t^3/M)*M - t^3 ≤ B) :
    (t^2-3/2)/(t^2-1) ≤ (t^3*B/t^8 + 3/t^2)*M^2 := by
  have t0 : 0 < t := by linarith only [ht]
  have r : 0 < t^2-1 := by nlinarith only [ht]
  let b := (t^3/M)^2 * ((t^2-3/2)/(t^3-t)) - 2*(t^3/M)*M - t^3
  calc
    _ = (t^3*b/t^8 + 3/t^2)*M^2 := by
      unfold b
      rw [show t^3-t = t*(t^2-1) by ring]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)) _) (sq_nonneg _)

theorem projection {t : ℕ} (ht : 2 ≤ t) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hf : Feasible μ) :
    ((t:ℝ)^2-3/2)/(t^2-1) ≤
      (IntegerSeries.coefficient t + 3/(t:ℝ)^2)*(μ.real (Set.Icc 0 1))^2 := by
  have r : 2*t ≤ t^3 := by
    have H : 2 ≤ t^2 := by nlinarith
    simpa only [pow_succ] using Nat.mul_le_mul_right t H
  let s := t^3-t
  have hst : t ≤ s := by unfold s; omega
  have hst' : s+t = t^3 := by unfold s; omega
  have hk : t^3-2*t+1+t ≤ s+1 := by unfold s; omega
  have hM : μ.real (Set.Icc (0:ℝ) 1) = μ.real Set.univ :=
    congrArg ENNReal.toReal (measure_of_measure_compl_eq_zero hf.1)
  have M : 0 < μ.real Set.univ := by
    rw [← hM]
    exact zero_lt_one.trans_le (one_le_rulerConstant.trans (rulerConstant_le_mass μ hf))
  let u := (t:ℝ)^3/μ.real Set.univ
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hK : u*((t:ℝ)*μ.real Set.univ) = ((t^4:ℕ):ℝ) := by
    unfold u
    push_cast
    field_simp
  have L := maximum hf ht hst hst' hk (by unfold u; positivity) hK
  have hs : (s:ℝ) = (t:ℝ)^3-t := by
    rw [show s = t^3-t from rfl,Nat.cast_sub (by omega : t ≤ t^3),Nat.cast_pow]
  rw [hs,Nat.cast_pow] at L
  rw [hM,IntegerSeries.coefficient]
  exact scale_bound ht' M L

theorem lower {t : ℕ} (ht : 2 ≤ t) :
    ((t:ℝ)^2-3/2)/(t^2-1) ≤
      (IntegerSeries.coefficient t + 3/(t:ℝ)^2)*rulerConstant^2 := by
  let B := IntegerSeries.coefficient t + 3/(t:ℝ)^2
  have hb : 0 < B := add_pos_of_pos_of_nonneg (IntegerSeries.coefficient_bounds ht).1
    (by positivity)
  have E : Real.sqrt ((((t:ℝ)^2-3/2)/(t^2-1))/B) ≤ rulerConstant := by
    obtain ⟨μ,hm,hf,_⟩ := exists_nearby_feasible (show (0:ℝ) < 1 by norm_num)
    rw [rulerConstant_eq_inf]
    refine le_csInf (show feasibleMasses.Nonempty from ⟨_,μ,hm,hf,rfl⟩) ?_
    rintro _ ⟨ν,hn,hv,rfl⟩
    exact Real.sqrt_le_iff.mpr ⟨measureReal_nonneg,(div_le_iff₀ hb).mpr (by
      rw [mul_comm]; exact projection ht ν hv)⟩
  have H := (div_le_iff₀ hb).mp (Real.sqrt_le_iff.mp E).2
  rw [mul_comm] at H
  exact H

theorem quadratic {t : ℕ} (ht : 2 ≤ t) :
    1-1/(t:ℝ)^2 ≤ (IntegerSeries.coefficient t + 3/(t:ℝ)^2)*rulerConstant^2 := by
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hm : 0 < (t:ℝ)^2-1 := by nlinarith only [ht']
  apply le_trans _ (lower ht)
  field_simp
  nlinarith only [ht']

end Ruler170.Balanced
#print axioms Ruler170.Balanced.quadratic
