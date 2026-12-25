module

public import Profiles.Specific
public import Profiles.Pairs
public import Mathlib.MeasureTheory.Group.AddCircle

/-!
# The arc of radius one cell in the circle of period p
-/
@[expose] public section
open MeasureTheory SparseRulers SparseRulers.Profiles SparseRulers.Histogram
open scoped ENNReal NNReal
namespace Ruler170.Example
open Ruler170.Pairs
noncomputable def wind (p : ℝ) : ℝ →+ AddCircle p :=
  ⟨⟨fun x ↦ (x : AddCircle p),rfl⟩,fun _ _ ↦ rfl⟩

noncomputable def arc (p : ℝ) : Set (AddCircle p) :=
  wind p '' Set.Icc (-width) width \ {0}

variable {p : ℝ}
theorem width_pos : 0 < width := by norm_num [width]
theorem width_le : width ≤ 1 := by norm_num [width]

theorem near_inj (hp : 1+width < p) {x y : ℝ}
    (hx : x ∈ Set.Icc (-1:ℝ) 1) (hy : y ∈ Set.Icc (-width) width)
    (e : wind p x = wind p y) : x = y := by
  by_cases h : x ≤ y
  · exact AddCircle.injOn_coe_Ico p x
      ⟨le_rfl,by linarith [width_pos]⟩ ⟨h,by linarith [hx.1,hy.2]⟩ e
  · exact AddCircle.injOn_coe_Ico p y
      ⟨le_of_not_ge h,by linarith [hx.2,hy.1]⟩ ⟨le_rfl,by linarith [width_pos]⟩ e

theorem near_zero (hp : 1+width < p) {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    wind p x = 0 ↔ x = 0 := by
  refine ⟨fun he ↦ near_inj hp hx ⟨neg_nonpos.mpr width_pos.le,width_pos.le⟩ he,?_⟩
  rintro rfl
  exact map_zero _

theorem near_arc (hp : 1+width < p) {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    wind p x ∈ arc p ↔ x ∈ Set.Icc (-width) width ∧ x ≠ 0 := by
  refine ⟨?_,fun h ↦ ⟨⟨x,h.1,rfl⟩,mt (near_zero hp hx).mp h.2⟩⟩
  rintro ⟨⟨y,hy,he⟩,hn⟩
  exact ⟨(near_inj hp hx hy he.symm).symm ▸ hy,mt (near_zero hp hx).mpr hn⟩

theorem arc_symmetric (x : AddCircle p) : -x ∈ arc p ↔ x ∈ arc p := by
  have one (u : AddCircle p) (hu : u ∈ arc p) : -u ∈ arc p := by
    rcases hu with ⟨⟨y,⟨hl,hr⟩,rfl⟩,hne⟩
    exact ⟨⟨-y,⟨by linarith,by linarith⟩,map_neg _ _⟩,neg_ne_zero.mpr hne⟩
  exact ⟨fun h ↦ by simpa only [neg_neg] using one _ h,one x⟩

theorem wind_cont (p : ℝ) : Continuous (wind p) := AddCircle.continuous_mk' p
theorem wind_meas : Measurable (wind p) := (wind_cont _).measurable

theorem arc_meas : MeasurableSet (arc p) :=
  (isCompact_Icc.image (wind_cont p)).measurableSet.diff (measurableSet_singleton _)

theorem push_diff (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (ac μ).map (wind p) = diff (μ.map (wind p)) := by
  unfold ac diff
  rw [Measure.map_conv_addMonoidHom _ wind_meas,Measure.map_map wind_meas measurable_neg,
    Measure.map_map measurable_neg wind_meas]
  rfl

theorem arc_eval (hp : 1+width < p) {d : ℝ} (hd : width ≤ d) (hu : d ≤ 1) :
    (seg (-d) d).map (wind p) (arc p) = ENNReal.ofReal (2*width) := by
  rw [Measure.map_apply wind_meas arc_meas,seg,Measure.restrict_apply (wind_meas arc_meas)]
  have he : wind p ⁻¹' arc p ∩ Set.Icc (-d) d = Set.Icc (-width) width \ {0} := by
    ext x
    constructor
    · rintro ⟨h,hx⟩
      exact (near_arc hp (Set.Icc_subset_Icc (neg_le_neg hu) hu hx)).mp h
    · rintro ⟨hx,hn⟩
      have hd' := Set.Icc_subset_Icc (neg_le_neg hd) hd hx
      exact ⟨(near_arc hp (Set.Icc_subset_Icc (neg_le_neg hu) hu hd')).mpr ⟨hx,hn⟩,hd'⟩
  rw [he,measure_sdiff_null (measure_singleton (0:ℝ)),Real.volume_Icc]
  congr 1
  ring

theorem seg_point (hp : 1+width < p) :
    (seg (-1) 1).map (wind p) {0} = 0 := by
  have h : MeasurableSet ({0} : Set (AddCircle p)) := measurableSet_singleton _
  rw [Measure.map_apply wind_meas h,seg,Measure.restrict_apply (wind_meas h)]
  exact measure_mono_null (fun x hx ↦ show x ∈ ({0} : Set ℝ) from
    (near_zero hp hx.2).mp hx.1) (measure_singleton _)
end Ruler170.Example
