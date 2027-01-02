module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic

@[expose] public section

/-! # Window masses of an arbitrary feasible measure

A point in bin `b` contributes to the `t` successive sites starting at `b`. A pair at
lag in `[(d-r)/k,(d+r)/k]` has bin difference within `r` of `d`. Counting these nested
intervals gives a lower bound for each discrete correlation, even for atomic measures.
-/

namespace SparseRulers

open MeasureTheory Set Finset
open scoped BigOperators Classical

/-- Domination is measure domination on the real line. The complement condition allows
atoms at both endpoints. Finiteness is supplied separately as `IsFiniteMeasure μ`. -/
def Feasible (μ : Measure ℝ) : Prop :=
  μ (Icc (0:ℝ) 1)ᶜ = 0 ∧ volume.restrict (Icc (-1:ℝ) 1) ≤ μ.conv (μ.map (fun x ↦ -x))

namespace MeasureGrid

private theorem diff_map (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (μ.prod μ).map (fun z : ℝ × ℝ ↦ z.1-z.2) = μ.conv (μ.map (fun x ↦ -x)) := by
  have he := Measure.map_prod_map μ μ measurable_id measurable_neg
  rw [Measure.map_id] at he
  rw [Measure.conv, he, Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def, sub_eq_add_neg]

private theorem family_bound {X I J : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] (s : Finset I) (t : Finset J) (A : I → Set X) (B : J → Set X)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) (hB : ∀ j ∈ t, MeasurableSet (B j))
    (hc : ∀ᵐ x ∂ν, (s.filter (fun i ↦ x ∈ A i)).card ≤ (t.filter (fun j ↦ x ∈ B j)).card) :
    ∑ i ∈ s, ν.real (A i) ≤ ∑ j ∈ t, ν.real (B j) := by
  let f i := (A i).indicator (fun _ : X ↦ (1:ℝ))
  let g j := (B j).indicator (fun _ : X ↦ (1:ℝ))
  have hf i (hi : i ∈ s) : Integrable (f i) ν := (integrable_const _).indicator (hA i hi)
  have hg j (hj : j ∈ t) : Integrable (g j) ν := (integrable_const _).indicator (hB j hj)
  have h := integral_mono_ae (integrable_finsetSum s hf) (integrable_finsetSum t hg) (by
    filter_upwards [hc] with x hx
    simpa only [Finset.sum_apply, f, g, Set.indicator_apply, sum_boole, Nat.cast_le] using hx)
  calc
    _ = ∑ i ∈ s, ∫ x, f i x ∂ν := sum_congr rfl fun i hi ↦ by simp [f, hA i hi]
    _ ≤ ∑ j ∈ t, ∫ x, g j x ∂ν := by simpa only [integral_finsetSum s hf, integral_finsetSum t hg] using h
    _ = _ := sum_congr rfl fun j hj ↦ by simp [g, hB j hj]

noncomputable def bin (k : ℕ) (x : ℝ) := ⌊(k : ℝ)*x⌋₊

def window (k t i : ℕ) : Set ℝ := {x | bin k x ≤ i ∧ i < bin k x+t}

private theorem window_measurable (k t i : ℕ) : MeasurableSet (window k t i) := by
  have hh : Measurable (bin k) := by unfold bin; fun_prop
  exact (measurableSet_le hh measurable_const).inter
    (measurableSet_lt measurable_const (hh.add_const t))

noncomputable def lagBand (k d r : ℕ) : Set ℝ := Icc (((d:ℝ)-r)/k) (((d:ℝ)+r)/k)

private theorem band_mass {μ : Measure ℝ} [IsFiniteMeasure μ] (hm : Feasible μ)
    {k d r : ℕ} (hk : 0 < k) (hr : r ≤ k) (hd : d+r ≤ k) :
    2*(r:ℝ)/k ≤ (μ.prod μ).real ((fun z : ℝ × ℝ ↦ z.1-z.2) ⁻¹' lagBand k d r) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hsub : lagBand k d r ⊆ Icc (-1:ℝ) 1 := by
    apply Set.Icc_subset_Icc
    · apply (le_div_iff₀ hk').mpr
      have h := (Nat.cast_le (α := ℝ)).mpr hr
      linarith [Nat.cast_nonneg (α := ℝ) d]
    · apply (div_le_iff₀ hk').mpr
      exact_mod_cast (by omega : d+r ≤ 1*k)
  have hν := hm.2 (lagBand k d r)
  have hmBand : MeasurableSet (lagBand k d r) := measurableSet_Icc
  rw [← diff_map, Measure.map_apply (by fun_prop) hmBand,
    Measure.restrict_apply hmBand, Set.inter_eq_left.mpr hsub] at hν
  have h := ENNReal.toReal_mono (measure_ne_top _ _) hν
  change volume.real (lagBand k d r) ≤ _ at h
  rw [lagBand, Real.volume_real_Icc_of_le (by gcongr; linarith [Nat.cast_nonneg (α := ℝ) r])] at h
  convert h using 1
  · ring
  · rfl

private theorem rectangle_count {k t d : ℕ} {x y : ℝ} (hk : 0 < k)
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    ((range t).filter fun r ↦ y-x ∈ lagBand k d r).card ≤
      ((range (k+t-d)).filter fun i ↦ x ∈ window k t i ∧ y ∈ window k t (i+d)).card := by
  let a := bin k x
  let b := bin k y
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hb : b ≤ k := Nat.floor_le_of_le (by nlinarith only [mul_le_mul_of_nonneg_left hy.2 hk'.le])
  have hax : (a:ℝ) ≤ k*x := Nat.floor_le (mul_nonneg hk'.le hx.1)
  have hby : (b:ℝ) ≤ k*y := Nat.floor_le (mul_nonneg hk'.le hy.1)
  have hxa : (k:ℝ)*x < a+1 := Nat.lt_floor_add_one _
  have hyb : (k:ℝ)*y < b+1 := Nat.lt_floor_add_one _
  let f (r : ℕ) := max a (b-d) + (t-1-r)
  apply card_le_card_of_injOn f
  · intro r hmem
    obtain ⟨hr, lo, hi⟩ := mem_filter.mp hmem
    have hrt := mem_range.mp hr
    have hl := (div_le_iff₀ hk').mp lo
    have hh := (le_div_iff₀ hk').mp hi
    have h1 : b ≤ a+d+r := by
      apply Nat.le_of_lt_succ
      exact_mod_cast (by linarith only [hby, hxa, hh] :
        (b:ℝ) < (a:ℝ)+d+r+1)
    have h2 : a+d ≤ b+r := by
      apply Nat.le_of_lt_succ
      exact_mod_cast (by linarith only [hax, hyb, hl] :
        (a:ℝ)+d < (b:ℝ)+r+1)
    apply Finset.mem_filter.mpr
    rw [Finset.mem_range]
    change f r < k+t-d ∧ (a ≤ f r ∧ f r < a+t) ∧ b ≤ f r+d ∧ f r+d < b+t
    dsimp [f]
    omega
  · intro i hi j hj he
    have hi' := mem_range.mp (mem_filter.mp hi).1
    have hj' := mem_range.mp (mem_filter.mp hj).1
    dsimp [f] at he
    omega

/-- Raw window masses sum to at most `t` times the total mass. Their lag products have
the explicit lower bound over the complete interior band. -/
theorem window_masses (μ : Measure ℝ) [IsFiniteMeasure μ] (hm : Feasible μ)
    {k t : ℕ} (hk : 0 < k) (ht : 0 < t) :
    ∃ w : ℕ → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ μ.real (Icc 0 1)) ∧
      (∑ i ∈ range (k+t), w i) ≤ t * μ.real (Icc 0 1) ∧
      ∀ d, d+t ≤ k+1 → (t:ℝ)*(t-1)/k ≤ ∑ i ∈ range (k+t-d), w i*w (i+d) := by
  let w (i : ℕ) := μ.real (window k t i)
  have mass : μ.real (Icc 0 1) = μ.real univ :=
    congrArg ENNReal.toReal (measure_of_measure_compl_eq_zero hm.1)
  refine ⟨w, fun i ↦ ⟨measureReal_nonneg, mass ▸ measureReal_mono (subset_univ _)⟩, ?_, ?_⟩
  · have h := family_bound μ (range (k+t)) (range t) (window k t) (fun _ ↦ univ)
      (fun i _ ↦ window_measurable ..) (fun _ _ ↦ MeasurableSet.univ) (by
        apply Filter.Eventually.of_forall
        intro x
        simp only [Set.mem_univ, filter_true, card_range]
        apply (card_le_card_of_injOn (t := range t) (fun i ↦ i-bin k x) ?_ ?_).trans_eq (card_range t)
        · intro i hi
          have ⟨_, hlo, hhi⟩ := mem_filter.mp hi
          exact Finset.mem_range.mpr (show i-bin k x < t by
            change bin k x ≤ i at hlo; change i < bin k x+t at hhi; omega)
        · intro i hi j hj he
          have h1 := (mem_filter.mp hi).2.1
          have h2 := (mem_filter.mp hj).2.1
          change i-bin k x = j-bin k x at he
          omega)
    simpa only [sum_const, card_range, nsmul_eq_mul, mass] using h
  · intro d hd
    let A (r : ℕ) := (fun z : ℝ × ℝ ↦ z.1-z.2) ⁻¹' lagBand k d r
    let B (i : ℕ) := window k t (i+d) ×ˢ window k t i
    have hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := ae_iff.mpr hm.1
    have cmp := family_bound (μ.prod μ) (range t) (range (k+t-d)) A B
      (fun _ _ ↦ (show Measurable (fun z : ℝ × ℝ ↦ z.1-z.2) by fun_prop) measurableSet_Icc)
      (fun i _ ↦ (window_measurable ..).prod (window_measurable ..)) (by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs, Measure.quasiMeasurePreserving_snd.ae hs] with z hz₁ hz₂
        simpa [A, B, and_comm] using rectangle_count (t := t) (d := d) hk hz₂ hz₁)
    have one (i : ℕ) : (μ.prod μ).real (B i) = w i * w (i+d) := by
      simp [Measure.real, B, w, Measure.prod_prod, mul_comm]
    simp only [one] at cmp
    apply le_trans _ ((sum_le_sum (s := range t) (fun r hr ↦ band_mass hm hk
      (show r ≤ k by have := mem_range.mp hr; omega) (by have := mem_range.mp hr; omega))).trans cmp)
    rw [← sum_div, ← mul_sum]
    have eq := congrArg (Nat.cast : ℕ → ℝ) (sum_range_id_mul_two t)
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_sub ht, Nat.cast_one] at eq
    apply le_of_eq
    congr 1
    linarith only [eq]

end MeasureGrid
end SparseRulers
