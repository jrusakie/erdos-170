module

public import IntegerSeries
import all IntegerSeries
import all Histogram

/-!
# An atom and a histogram with two row tests per cell

The measure bound on one cell uses two adjacent difference classes and
the atom. Overlapping row classes may be reused on adjacent cells because
we compare restricted measures locally before taking the union.
-/
@[expose] public section
open Finset MeasureTheory
open scoped ENNReal NNReal Classical
namespace SparseRulers.Profiles
open Histogram IntegerSeries

private theorem twin {ι : Type} [Fintype ι] (site : ι → ℕ) (i q : ℕ) (h : ℝ)
    (hi : q ≤ Histogram.multiplicity site i) (hj : q ≤ Histogram.multiplicity site (i+1:ℕ)) :
    ((q:ℝ≥0∞) * ENNReal.ofReal h) • strip h i ≤
      (base site h).conv ((base site h).map Neg.neg) := by
  let rows : Finset ℤ := {(i:ℤ), ((i+1:ℕ):ℤ)}
  let diff (p : ι × ι) : ℤ := (site p.1:ℤ)-site p.2
  have tile : seg (i*h) (i*h+h+h) ≤ ∑ d ∈ rows, strip h d := by
    have sub : Set.Icc (i*h) (i*h+h+h) ⊆
        Set.Icc (i*h) (i*h+h) ∪ Set.Icc (i*h+h) (i*h+h+h) := by
      intro x hx
      exact (le_total x (i*h+h)).elim (fun h ↦ Or.inl ⟨hx.1,h⟩) (fun h ↦ Or.inr ⟨h,hx.2⟩)
    unfold rows
    rw [sum_insert (by simp),sum_singleton]
    apply (Measure.restrict_mono sub (le_refl (volume : Measure ℝ))).trans
    convert Measure.restrict_union_le _ _ using 1
    dsimp only [strip,seg]
    push_cast
    ring_nf
  have two : (q:ℝ≥0∞) • seg (i*h) (i*h+h+h) ≤
      ∑ p : ι × ι, strip h (diff p) := by
    refine Measure.le_iff.mpr fun E hE ↦ ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
    calc
      _ ≤ q * ((∑ d ∈ rows, strip h d) E) := mul_le_mul_right (tile E) _
      _ = ∑ d ∈ rows, (q:ℝ≥0∞)*(strip h d) E := by rw [Measure.finsetSum_apply, mul_sum]
      _ ≤ ∑ d ∈ rows, ∑ p ∈ univ.filter (fun p ↦ diff p = d), (strip h (diff p)) E := by
        refine sum_le_sum fun d hd ↦ ?_
        have hn : q ≤ Histogram.multiplicity site d := by
          rcases mem_insert.mp hd with rfl|hd
          · exact hi
          · rwa [mem_singleton.mp hd]
        calc
          _ ≤ (Histogram.multiplicity site d:ℕ) * (strip h d) E := by gcongr
          _ = _ := by
            have hsum : (∑ p ∈ univ.filter (fun p ↦ diff p = d), (strip h (diff p)) E) =
                ∑ _p ∈ univ.filter (fun p ↦ diff p = d), (strip h d) E :=
              sum_congr rfl fun p hp ↦ by rw [(mem_filter.mp hp).2]
            rw [hsum, sum_const, nsmul_eq_mul]
            rfl
      _ ≤ _ := by
        rw [sum_fiberwise_eq_sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ ↦ bot_le)
  rw [base_corr]
  have he : strip h i = seg (i*h) (i*h+h) := by simp [strip]
  rw [he,←smul_smul]
  calc
    _ ≤ (q:ℝ≥0∞) • ((seg (-h) 0).conv (seg (i*h) (i*h+h+h))) :=
      Measure.le_iff.mpr fun E _ ↦ mul_le_mul_right ((interior_average _ _ h) E) _
    _ = ((q:ℝ≥0∞) • seg (i*h) (i*h+h+h)).conv (seg (-h) 0) := by
      rw [Measure.conv_comm (seg (-h) 0), Measure.conv_smul_left]
    _ ≤ _ := conv_mono two le_rfl

def siteOf {m : ℕ} (a : Fin m → ℕ) (p : Copies a) := p.1.val

theorem two_rows {m : ℕ} (a : Fin m → ℕ) (i : ℕ) (h : ℝ) :
    (((min (row a i) (row a (i+1)):ℕ):ℝ≥0∞)*ENNReal.ofReal h) • strip h i ≤
      (base (siteOf a) h).conv ((base (siteOf a) h).map Neg.neg) :=
  twin _ _ _ _ ((min_le_left ..).trans (row_le_pairs ..)) ((min_le_right ..).trans (row_le_pairs ..))

theorem at_site {m : ℕ} (a : Fin m → ℕ) (i : Fin m) (h : ℝ) :
    ((a i:ℕ):ℝ≥0∞) • strip h i.val ≤ base (siteOf a) h := by
  refine Measure.le_iff.mpr fun E _ ↦ ?_
  rw [Measure.smul_apply,smul_eq_mul,base,Measure.finsetSum_apply,Fintype.sum_sigma]
  apply le_trans _ (single_le_sum (f:=fun i ↦ ∑ j : Fin (a i), (strip h (siteOf a ⟨i,j⟩)) E)
    (fun _ _ ↦ bot_le) (mem_univ i))
  simp [siteOf,nsmul_eq_mul]

noncomputable def withAtom {m : ℕ} (a : Fin m → ℕ) (h : ℝ) (u b : ℝ≥0) : Measure ℝ :=
  u • Measure.dirac 0 + b • base (siteOf a) h

instance {m : ℕ} (a : Fin m → ℕ) (h : ℝ) (u b : ℝ≥0) :
    IsFiniteMeasure (withAtom a h u b) := by unfold withAtom; infer_instance

noncomputable abbrev ac (μ : Measure ℝ) := μ.conv (μ.map Neg.neg)

private theorem add_atom (μ : Measure ℝ) [IsFiniteMeasure μ] (u b : ℝ≥0) :
    (b*b) • ac μ + (b*u) • μ ≤ ac (u • Measure.dirac 0 + b • μ) := by
  unfold ac
  rw [Measure.map_add _ _ measurable_neg,Measure.map_smul _ measurable_neg.aemeasurable,
    Measure.map_smul _ measurable_neg.aemeasurable, Measure.map_dirac' measurable_neg,neg_zero,
    Measure.add_conv, Measure.conv_add (b • μ),scale_pair b u,scale_pair b b,Measure.conv_dirac_zero]
  rw [add_comm ((b*b) • _)]
  exact Measure.le_iff.mpr fun E _ ↦ by rw [Measure.add_apply]; exact le_add_self

theorem cell_cost {m : ℕ} (a : Fin m → ℕ) (i : Fin m) {h : ℝ} (hh : 0 ≤ h)
    (u b : ℝ≥0) {γ : ℝ}
    (margin : γ ≤ b*b*(min (row a i) (row a (i.val+1)):ℕ)*h+(b:ℝ)*u*(a i)) :
    ENNReal.ofReal γ • strip h i.val ≤ ac (withAtom a h u b) := by
  have row_bound := two_rows a i h
  have point := at_site a i h
  apply le_trans _ (add_atom (base (siteOf a) h) u b)
  refine Measure.le_iff.mpr fun E _ ↦ ?_
  have scale (x : ℝ≥0) (a : ℝ≥0∞) : x • a = (x:ℝ≥0∞)*a := rfl
  simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,scale]
  have he := ENNReal.ofReal_le_ofReal margin
  rw [ENNReal.ofReal_add (by positivity) (by positivity)] at he
  simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ (b:ℝ)), ENNReal.ofReal_mul (by positivity :
    0 ≤ (b:ℝ)*(b:ℝ)), ENNReal.ofReal_mul (by positivity : 0 ≤ (b:ℝ)*(u:ℝ)),
    ENNReal.ofReal_mul (by positivity :
    0 ≤ (b:ℝ)*(b:ℝ)*(min (row a i) (row a (i.val+1)):ℕ)), ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_natCast] at he
  apply (mul_le_mul_left he ((strip h i.val) E)).trans
  rw [add_mul]
  have hx := row_bound E
  have hy := point E
  simp only [Measure.smul_apply,smul_eq_mul] at hx hy
  apply add_le_add
  · simpa only [ENNReal.coe_mul,mul_assoc,ac] using mul_le_mul_right hx ((b:ℝ≥0∞)*b)
  · simpa only [ENNReal.coe_mul,mul_assoc] using mul_le_mul_right hy ((b:ℝ≥0∞)*u)

end SparseRulers.Profiles
#print axioms SparseRulers.Profiles.cell_cost
