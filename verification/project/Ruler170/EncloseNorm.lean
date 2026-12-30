module

public import Ruler170.EncloseCost

/-!
# Combining the signed and unsigned costs
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

variable {f : Data} {u : Panel} (v : f.valid = true) (a : u.valid = true)
include v a

theorem crossing (e : narrow f u ⟨-2100000,2100000⟩ = true) :
    size (piece f u) ≤ ((u.r:ℝ)/B - u.l/B)*2.1 := by
  let c := (fun _ : ℝ ↦ (2.1:ℝ))
  have J : IntegrableOn c (hull u) := integrableOn_const measure_Icc_lt_top.ne
  have L (x : ℝ) : |piece f u x| ≤ (hull u).indicator c x := by
    by_cases h : x ∈ hull u
    · have C := piece_bound v a e (by norm_num) (by norm_num) x
      norm_num at C
      rw [indicator_of_mem h]
      change _ ≤ (2.1:ℝ)
      exact abs_le.mpr ⟨by linarith only [C.1],by linarith only [C.2]⟩
    rw [piece,single u x a,indicator_of_notMem (show x ∉ domain u from fun m ↦ h (Chain.contains m)),
      zero_div,abs_zero,indicator_of_notMem h]
  have E := integral_mono (piece_area a f).1.abs
    ((integrable_indicator_iff measurableSet_Icc).mpr J) L
  rw [integral_indicator measurableSet_Icc] at E
  unfold c at E
  rw [setIntegral_const,Real.volume_real_Icc_of_le (edge_le.mpr (valid u a).le),
    smul_eq_mul] at E
  exact E

theorem approved (H : good f u = true) :
    size (piece f u) ≤ (bill f u:ℝ) := by
  rw [good,Bool.or_eq_true,Bool.or_eq_true] at H
  rw [bill]
  split
  · next e =>
    have E (x : ℝ) : 0 ≤ piece f u x := by
      simpa only [Int.cast_zero,zero_div] using
        (piece_bound v a e (by norm_num) (by norm_num) x).1
    unfold size
    simp_rw [abs_of_nonneg (E _)]
    exact (piece_area a f).2.le
  · next e =>
    split
    · next d =>
      have E (x : ℝ) : piece f u x ≤ 0 := by
        simpa only [Int.cast_zero,zero_div] using
          (piece_bound v a d (by norm_num) (by norm_num) x).2
      unfold size
      simp_rw [abs_of_nonpos (E _)]
      rw [integral_neg,(piece_area a f).2,Rat.cast_neg]
    · next d =>
      have R := H.resolve_left (fun g ↦ g.elim e d)
      simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_natCast,Rat.cast_ofScientific]
        using crossing v a R

end Ruler170.Enclose
#print axioms Ruler170.Enclose.approved
