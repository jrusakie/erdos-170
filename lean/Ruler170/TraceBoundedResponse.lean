module

public import Ruler170.TraceFixedModel

/-!
# Normalizing the response before the variance and the competitor

The two cutoffs use the same raw Borel function. The normalization is
the identity on every admissible response, including the values at b
and 1.2. The geometry uses the rational cutoff even when the response
used in the line has the actual cutoff.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section

namespace Ruler170.Wirtinger.Trace
open Ruler170.Borel Ruler170.Stationary Ruler170.Shares

def guarded (b : ℝ) (Y : Test) (t : ℝ) : ℝ :=
  if t < b then 0 else
  if t ≤ 1 then max (-7) (min (if t ≤ 0.27 then 3.7 else 7) (Y.val t)) else
  if t ≤ 1.2 then max (-9) (min 9 (Y.val t)) else Y.val t

theorem guarded_good (b : ℝ) (Y : Test) : Good (guarded b Y) := by
  obtain ⟨K,H⟩ := (good Y).bdd
  refine ⟨?_,max 9 K,fun t ↦ ?_⟩
  · unfold guarded
    refine Measurable.ite measurableSet_Iio measurable_const ?_
    refine Measurable.ite measurableSet_Iic ?_ ?_
    · exact measurable_const.max ((Measurable.ite measurableSet_Iic
        measurable_const measurable_const).min (good Y).meas)
    exact Measurable.ite measurableSet_Iic
      (measurable_const.max (measurable_const.min (good Y).meas)) (good Y).meas
  unfold guarded
  split
  · rw [abs_zero]; exact le_trans (by norm_num) (le_max_left ..)
  split
  · apply le_trans _ (le_max_left ..)
    rw [abs_le]
    refine ⟨le_trans (by norm_num) (le_max_left ..),max_le (by norm_num)
      (le_trans (min_le_left ..) ?_)⟩
    split <;> norm_num
  split
  · apply le_trans _ (le_max_left ..)
    rw [abs_le]
    exact ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩
  exact (H t).trans (le_max_right ..)

def normalizeY (b : ℝ) (Y : Test) : Test := ⟨_,guarded_good b Y⟩

theorem normalized_bounds (b : ℝ) (Y : Test) : ResponseBounds b (normalizeY b Y) := by
  refine ⟨fun t e ↦ ?_,fun t e ↦ ?_,fun t e ↦ ?_,fun t e ↦ ?_⟩
  · exact ite_eq_left e
  · change guarded b Y t ≤ 3.7
    rw [guarded,ite_eq_right e.1.not_gt,ite_eq_left (e.2.trans (show (0.27:ℝ) ≤ 1 by norm_num)),
      ite_eq_left e.2]
    exact max_le (by norm_num) (min_le_left ..)
  · change |guarded b Y t| ≤ 7
    rw [guarded,ite_eq_right e.1.not_gt,ite_eq_left e.2,abs_le]
    refine ⟨le_max_left ..,max_le (by norm_num) ((min_le_left ..).trans ?_)⟩
    split <;> norm_num
  change |guarded b Y t| ≤ 9
  rw [guarded]
  split
  · norm_num
  split
  · rw [abs_le]
    exact ⟨le_trans (by norm_num) (le_max_left ..),max_le (by norm_num)
      ((min_le_left ..).trans (by split <;> norm_num))⟩
  rw [ite_eq_left e.2,abs_le]
  exact ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩

theorem ResponseBounds.normalize_eq {b : ℝ} {Y : Test} (u : ResponseBounds b Y) :
    normalizeY b Y = Y := by
  apply Subtype.ext
  funext t
  change guarded b Y t = Y.val t
  unfold guarded
  split
  · exact (u.left t ‹t < b›).symm
  rename_i e
  have l := le_of_not_gt e
  split
  · rename_i h
    obtain ⟨m,M⟩ := abs_le.mp (u.size t ⟨l,h⟩)
    have z : Y.val t ≤ (if t ≤ 0.27 then 3.7 else 7) := by
      split
      · exact u.early t ⟨l,‹t ≤ 0.27›⟩
      exact M
    rw [min_eq_right z,max_eq_right m]
  rename_i h
  split
  · obtain ⟨m,M⟩ := abs_le.mp (u.tail t ⟨(lt_of_not_ge h).le,‹t ≤ 1.2›⟩)
    rw [min_eq_right M,max_eq_right m]
  rfl

theorem normalized_table {b : ℝ} (n : Near b) (Y : Test) :
    ResponseTable (normalizeY b Y) (normalizeY b₀ Y) := by
  refine ⟨(normalized_bounds b₀ Y).exact_table.size,fun t _ u ↦ ?_⟩
  have E : t < b ↔ t < b₀ := by
    refine ⟨fun h ↦ h.trans_le n.side,fun h ↦ ?_⟩
    by_contra! p
    have e : 0 ≤ Pair.ε := by norm_num [Pair.ε]
    exact u ⟨by linarith only [n.small,p],by linarith only [h,e]⟩
  change |guarded b Y t - guarded b₀ Y t| ≤ _
  simp only [guarded,E,sub_self,abs_zero]
  norm_num

end Ruler170.Wirtinger.Trace

namespace Ruler170.Stationary.Solution
open Ruler170.Enclose Ruler170.Wirtinger.Trace Ruler170.Borel Ruler170.Shares
variable {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w)

def boundedSource (A : Axes) (Y : Test) : Source :=
  S.fixedSource A (normalizeY b Y) (normalizeY b₀ Y)

theorem bounded_fixed (A : Axes) (Y : Test) : (S.boundedSource A Y).FixedModel := by
  have e := (verified_residuals.narrow.toTables.arc.locate S).2.2
  have n : Near b := ⟨S.1.start_pos,(sub_pos.mp e.1).le,e.2.1.le⟩
  exact S.fixed_model (normalized_bounds b Y) (normalized_table n Y) A

end Ruler170.Stationary.Solution
open Ruler170.Wirtinger.Trace Ruler170.Stationary.Solution
#check @bounded_fixed
#print axioms normalized_bounds
#print axioms ResponseBounds.normalize_eq
#print axioms normalized_table
#print axioms bounded_fixed
