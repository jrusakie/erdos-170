module

public import Profiles.Segments
public import Ruler170.Witness
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
# The explicit 256-cell measure, including its initial gap and its excess

All information about the retained vector is obtained by the kernel from
the same packed witness used for the unconditional upper bound.
-/
@[expose] public section
open Finset MeasureTheory
open scoped ENNReal NNReal
namespace Ruler170.Example
open Ruler170.Packed SparseRulers SparseRulers.Histogram SparseRulers.Profiles
open SparseRulers.IntegerSeries

def weights (i : Fin 256) : ℕ := v i.val
noncomputable def width : ℝ := 1/256
noncomputable def fixed : ℝ≥0 := ⟨3133/5000, by norm_num⟩
noncomputable def scaleV : ℝ≥0 := ⟨1/100000, by norm_num⟩
theorem val_fixed : (fixed:ℝ) = 3133/5000 := rfl
theorem val_scale : (scaleV:ℝ) = 1/100000 := rfl
noncomputable def law : FiniteMeasure ℝ :=
  ⟨withAtom weights width fixed scaleV, inferInstance⟩

theorem row_corr (d : ℕ) : row weights d = corr 256 v v d :=
  Fin.sum_univ_eq_sum_range (fun i ↦ v i * v (i+d)) _

theorem numrows (i : Fin 256) :
    2560000000000 ≤ min (row weights i) (row weights (i.val+1)) + 16040960*weights i := by
  rw [row_corr,row_corr,←min_add_add_right]
  exact le_min (valid i i.isLt 0 (by decide)) (valid i i.isLt 1 (by decide))

theorem admissible : Feasible (law : Measure ℝ) := by
  apply withAtom_feasible weights (show (256:ℝ)*width=1 by norm_num [width])
    (by norm_num [width]) fixed scaleV
  intro i
  have hh : (2560000000000:ℝ) ≤
      (min (row weights i) (row weights (i.val+1)):ℕ) + (16040960:ℝ)*weights i := by
    exact_mod_cast numrows i
  simp only [val_scale,width,val_fixed]
  linarith only [hh]

theorem law_mass : (law.mass:ℝ) = 10001341/6400000 := by
  have hs : ∑ i, weights i = 23964404 := (Fin.sum_univ_eq_sum_range v 256).trans total
  have h := withAtom_mass weights (show 0 ≤ width by norm_num [width]) fixed scaleV
  rw [hs] at h
  change (withAtom weights width fixed scaleV).real Set.univ = _
  rw [h]
  norm_num [width,val_fixed,val_scale]

theorem vacant (i : ℕ) (hi : i < 35) : v i = 0 := by
  have gap : X % B^35 = 0 := by decide +kernel
  have e := enc_dec X 35
  have h := Nat.mod_add_div X (B^35)
  rw [gap] at h
  have hz : P 35 v = 0 := Nat.add_right_cancel (e.trans h.symm)
  have he : v i * B^i ≤ P 35 v :=
    single_le_sum (f:=fun i ↦ v i*B^i) (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hi)
  rw [hz] at he
  exact (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero he)).resolve_right (pow_pos bpos _).ne'

private theorem first (f : ℕ → ℕ) (hf : f 0 < B) :
    P 256 f % B = f 0 := by
  rw [show 256 = (1:ℕ)+255 from rfl, Packed.split, pow_one,Nat.add_mul_mod_self_left]
  simpa [P] using Nat.mod_eq_of_lt hf

theorem adjacent :
    row weights 0 = 3225845913064 ∧ row weights 1 = 3213022435495 := by
  have h (e : ℕ) : P 256 (test e) % B = row weights e := by
    rw [first _ (testlt e _ (by decide)),test, vacant _ (by decide), row_corr]
    simp
  have h₀ := h 0
  have h₁ := h 1
  rw [ptest0] at h₀
  rw [ptest1] at h₁
  rw [←h₀,←h₁]
  decide +kernel

theorem excess :
    ENNReal.ofReal (5/4) • seg (-width) width ≤ ac (law : Measure ℝ) := by
  let c := ENNReal.ofReal (5/4)
  have h : c • seg 0 width ≤ ac (law : Measure ℝ) := by
    have hh := cell_cost weights (0 : Fin 256) (show 0 ≤ width by norm_num [width])
      fixed scaleV (γ:=5/4) (by
        change (5:ℝ)/4 ≤ _ * (min (row weights 0) (row weights 1):ℕ)*width+
          (scaleV:ℝ)*fixed*weights 0
        rw [adjacent.1,adjacent.2,show weights 0 = 0 from vacant 0 (by decide)]
        norm_num [val_fixed,val_scale,width])
    simpa only [strip,Fin.val_zero,Nat.cast_zero,Int.cast_zero,zero_mul,zero_add] using! hh
  have hm := mirror h
  rw [neg_zero] at hm
  let ν := c • (volume : Measure ℝ)
  rw [seg,←Measure.restrict_smul]
  apply glue_any ν (b:=0)
  · unfold ν; rw [Measure.restrict_smul]; exact hm
  · unfold ν; rw [Measure.restrict_smul]; exact h

end Ruler170.Example
#print axioms Ruler170.Example.admissible
#print axioms Ruler170.Example.excess
