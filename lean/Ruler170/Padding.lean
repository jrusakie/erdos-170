module

public import Ruler170.OperatorBound
public import Ruler170.Truncation

/-!
# Moving three trial functions to a new endpoint

The primal function is extended by zero, and each response by its
value at the reference node. The correction is supported in a single
short interval. These are pointwise representatives.
-/

@[expose] public section
open MeasureTheory Set
noncomputable section

namespace Ruler170.Stationary

def padded (s : ℝ) (v : ℝ → ℝ) (c : ℝ) :=
  cut s (fun t ↦ if t < b₀ then c else v t)

namespace Pad

variable {s c K : ℝ} {v u : ℝ → ℝ}

theorem point {t : ℝ} (ht : t ∈ Icc s 1) :
    padded s v c t = if t < b₀ then c else v t :=
  by rw [padded,cut,indicator_of_mem ht]

theorem late {t : ℝ} (hv : Piece b₀ v) (hs : s ∈ axis) (ht : 0.160297 ≤ t) :
    padded s v c t = v t := by
  by_cases e : t ≤ 1
  · rw [point ⟨le_trans (axis_bounds hs).2 ht,e⟩]
    simp [not_lt.mpr (le_trans (axis_bounds centre_mem).2 ht)]
  · rw [hv.off t (fun h ↦ e h.2)]
    rw [padded,cut,indicator_of_notMem (show t ∉ Icc s 1 from fun h ↦ e h.2)]

theorem height (h : ∀ t, |v t| ≤ K) (hc : |c| ≤ K) (t : ℝ) :
    |padded s v c t| ≤ K := by
  by_cases ht : t ∈ Icc s 1
  · rw [point ht]
    split <;> first | exact hc | exact h _
  · rw [padded,cut,indicator_of_notMem ht,abs_zero]
    exact (abs_nonneg _).trans hc

theorem piece (hv : Piece b₀ v) (s c : ℝ) : Piece s (padded s v c) := by
  obtain ⟨M,hM⟩ := hv.bdd
  have b : Measurable (fun t ↦ if t < b₀ then c else v t) :=
    Measurable.ite measurableSet_Iio measurable_const hv.meas
  exact ⟨b.indicator measurableSet_Icc,
    ⟨max M |c|,height (fun t ↦ (hM t).trans (le_max_left _ _)) (le_max_right _ _)⟩,
    fun _ e ↦ by rw [padded,cut,indicator_of_notMem e]⟩

theorem zero_on (hv : Piece b₀ v) {t : ℝ} (ht : t ∈ Icc s 1) :
    padded s v 0 t = v t := by
  rw [point ht]
  split
  · rename_i h
    exact (hv.off t (fun e ↦ not_lt.mpr e.1 h)).symm
  · rfl

theorem strip (hv : Piece b₀ v) (t : ℝ) (ht : t ∉ Icc (min s b₀) (max s b₀)) :
    (padded s v c - v) t = 0 := by
  rw [Pi.sub_apply,sub_eq_zero]
  by_cases hu : t ∈ Icc s 1
  · rw [point hu]
    split
    · rename_i h
      exact False.elim (ht ⟨(min_le_left _ _).trans hu.1,
        h.le.trans (le_max_right _ _)⟩)
    · rfl
  · rw [(piece hv s c).off t hu]
    refine (hv.off t (fun e ↦ ht ⟨(min_le_right _ _).trans e.1,?_⟩)).symm
    exact (le_of_not_ge (fun h ↦ hu ⟨h,e.2⟩)).trans (le_max_left _ _)

theorem diff (hv : Piece b₀ v) (hs : s ∈ axis) (hc : |c| ≤ K)
    (test : ∀ t ∈ Icc b₀ 0.160297, |v t| ≤ K) (t : ℝ) :
    |padded s v c t - v t| ≤ K := by
  by_cases ht : t ∈ Icc s 1
  · rw [point ht]
    split
    · rename_i h
      rw [hv.off t (fun e ↦ not_lt.mpr e.1 h),sub_zero]
      exact hc
    · rw [sub_self,abs_zero]
      exact (abs_nonneg _).trans hc
  · rw [(piece hv s c).off _ ht,zero_sub,abs_neg]
    by_cases hu : t ∈ Icc b₀ 1
    · have h := le_of_not_ge (fun h ↦ ht ⟨h,hu.2⟩)
      exact test t ⟨hu.1,h.trans (axis_bounds hs).2⟩
    · rw [hv.off _ hu,abs_zero]
      exact (abs_nonneg _).trans hc

theorem cost (hv : Piece b₀ v) (hs : s ∈ axis) (hc : |c| ≤ K)
    (test : ∀ t ∈ Icc b₀ 0.160297, |v t| ≤ K) :
    size (padded s v c-v) ≤ 0.0001*K := by
  have ne : min s b₀ ≤ max s b₀ := (min_le_left _ _).trans (le_max_left _ _)
  have pay : |s-b₀| ≤ 0.0001 := by
    obtain ⟨L,U⟩ := axis_bounds hs
    unfold b₀
    apply abs_le.mpr
    constructor <;> linarith
  have off (x : ℝ) (hx : x ∉ Icc (min s b₀) (max s b₀)) :
      |(padded s v c-v) x| = 0 := by rw [strip hv _ hx,abs_zero]
  have bd (x : ℝ) (_ : x ∈ Icc (min s b₀) (max s b₀)) :
      ‖|(padded s v c-v) x|‖ ≤ K := by
    rw [Real.norm_eq_abs,abs_abs]
    exact diff hv hs hc test x
  unfold size
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero off]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top bd).trans
  rw [Real.volume_real_Icc_of_le ne,max_sub_min_eq_abs,abs_sub_comm b₀ s,mul_comm]
  exact mul_le_mul_of_nonneg_right pay ((abs_nonneg _).trans hc)

theorem area {s r : ℝ} (hu : Piece s u) (hv : Piece r v) :
    size u ≤ size v + size (u-v) := by
  unfold size
  have hs : Integrable (fun x ↦ |(u-v) x|) := (hu.integrable.sub hv.integrable).abs
  rw [← integral_add hv.integrable.abs hs]
  apply integral_mono hu.integrable.abs (hv.integrable.abs.add hs)
  intro x
  simp only [Pi.add_apply,Pi.sub_apply]
  simpa only [sub_zero,add_comm] using abs_sub_le (u x) (v x) 0

end Pad
end Ruler170.Stationary
#print axioms Ruler170.Stationary.Pad.cost
