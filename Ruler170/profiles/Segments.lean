module

public import Profiles.Cells
import all Histogram

/-!
# Local domination on adjacent intervals and real-line symmetry
-/
@[expose] public section
open Finset MeasureTheory
open scoped ENNReal NNReal
namespace SparseRulers.Profiles
open Histogram IntegerSeries

theorem ac_neg (μ : Measure ℝ) [IsFiniteMeasure μ] : (ac μ).map Neg.neg = ac μ := by
  let f : ℝ →+ ℝ := -AddMonoidHom.id ℝ
  have hh : Measurable f := measurable_neg
  have he : (μ.map Neg.neg).map f = μ := by
    rw [Measure.map_map hh measurable_neg]
    have h : f ∘ Neg.neg = id := by ext x; simp [f]
    rw [h,Measure.map_id]
  have h := Measure.map_conv_addMonoidHom (μ:=μ) (ν:=μ.map Neg.neg) f hh
  rw [he,Measure.conv_comm (μ.map f) μ] at h
  exact h

theorem mirror {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ} {w : ℝ≥0∞}
    (h : w • seg a b ≤ ac μ) : w • seg (-b) (-a) ≤ ac μ := by
  rw [←reflected,←Measure.map_smul _ measurable_neg.aemeasurable,←ac_neg μ]
  refine Measure.le_iff.mpr fun E hE ↦ ?_
  rw [Measure.map_apply measurable_neg hE,Measure.map_apply measurable_neg hE]
  exact h _

theorem glue_any (baseM : Measure ℝ) {a b c : ℝ} {ν : Measure ℝ}
    (h₁ : baseM.restrict (Set.Icc a b) ≤ ν) (h₂ : baseM.restrict (Set.Icc b c) ≤ ν) : baseM.restrict (Set.Icc a c) ≤ ν := by
  let I := Set.Icc a b
  have hi : MeasurableSet I := measurableSet_Icc
  have step : (baseM.restrict (Set.Icc a c)).restrict I ≤ ν.restrict I := by
    rw [Measure.restrict_restrict hi]
    apply (Measure.restrict_mono (Set.inter_subset_left ..) (le_refl baseM)).trans
    have hh := Measure.restrict_mono (Set.Subset.refl I) h₁
    simpa only [Measure.restrict_restrict hi,I,Set.inter_self] using hh
  have last : (baseM.restrict (Set.Icc a c)).restrict Iᶜ ≤ ν.restrict Iᶜ := by
    have hsub : Iᶜ ∩ Set.Icc a c ⊆ Iᶜ ∩ Set.Icc b c := by
      intro x hx
      exact ⟨hx.1, le_of_not_ge (fun h ↦ hx.1 ⟨hx.2.1,h⟩), hx.2.2⟩
    rw [Measure.restrict_restrict hi.compl]
    apply (Measure.restrict_mono hsub (le_refl baseM)).trans
    rw [←Measure.restrict_restrict hi.compl]
    exact Measure.restrict_mono (Set.Subset.refl _) h₂
  simpa only [Measure.restrict_add_restrict_compl hi] using add_le_add step last

theorem glue {a b c : ℝ} {ν : Measure ℝ}
    (h₁ : seg a b ≤ ν) (h₂ : seg b c ≤ ν) : seg a c ≤ ν := glue_any volume h₁ h₂

theorem cover {ν : Measure ℝ} {m : ℕ} {h : ℝ}
    (hh : (m:ℝ)*h=1) (H : ∀ i : Fin m, strip h i.val ≤ ν) :
    seg 0 1 ≤ ν := by
  have go (k : ℕ) (hk : k ≤ m) : seg 0 (k*h) ≤ ν := by
    induction k with
    | zero => simp [seg]; exact bot_le
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      apply glue (ih (Nat.le_of_succ_le hk))
      simpa only [strip,Int.cast_natCast] using H ⟨k,hk⟩
  rw [←hh]
  exact go m le_rfl

theorem combined {m : ℕ} (a : Fin m → ℕ) {h : ℝ} (hh : (m:ℝ)*h=1)
    (hpos : 0 ≤ h) (u b : ℝ≥0)
    (check : ∀ i : Fin m, (1:ℝ) ≤
      b*b*(min (row a i) (row a (i.val+1)):ℕ)*h+(b:ℝ)*u*(a i)) :
    seg (-1) 1 ≤ ac (withAtom a h u b) := by
  have high : seg 0 1 ≤ ac (withAtom a h u b) := by
    apply cover hh
    intro i
    simpa only [ENNReal.ofReal_one,one_smul] using cell_cost a i hpos u b (check i)
  apply glue _ high
  have low := mirror (μ:=withAtom a h u b) (w:=1) (a:=0) (b:=1)
    (by simpa only [one_smul] using high)
  simpa only [neg_zero,one_smul] using low

theorem withAtom_mass {m : ℕ} (a : Fin m → ℕ) {h : ℝ} (hh : 0 ≤ h) (u b : ℝ≥0) :
    (withAtom a h u b).real Set.univ =
      (u:ℝ) + b * ((∑ i, a i : ℕ) * h) := by
  have hbody : (base (siteOf a) h).real Set.univ = ((∑ i, a i:ℕ):ℝ)*h := by
    simp only [measureReal_def,base,Measure.finsetSum_apply,strip,seg,Measure.restrict_apply_univ,
      Real.volume_Icc,add_sub_cancel_left,sum_const,card_univ,nsmul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_natCast,ENNReal.toReal_ofReal hh]
    simp [Copies,Fintype.card_sigma]
  unfold withAtom
  rw [measureReal_add_apply,measureReal_nnreal_smul_apply,measureReal_nnreal_smul_apply,hbody]
  simp

theorem support_base {m : ℕ} (a : Fin m → ℕ) {h : ℝ} (hh : (m:ℝ)*h=1) (hpos : 0 ≤ h)
    {r : ℝ} (low : ∀ i : Fin m, 0 < a i → r ≤ i.val*h) :
    base (siteOf a) h (Set.Icc r 1)ᶜ = 0 := by
  rw [base,Measure.finsetSum_apply]
  apply sum_eq_zero
  intro p _
  have sub : Set.Icc ((siteOf a p:ℤ)*h) ((siteOf a p:ℤ)*h+h) ⊆ Set.Icc r 1 := by
    apply Set.Icc_subset_Icc
    · simpa only [siteOf, Int.cast_natCast] using low p.1 (Nat.zero_lt_of_lt p.2.isLt)
    · have hpm : (p.1.val:ℝ)+1 ≤ m := by exact_mod_cast p.1.isLt
      simp only [siteOf,Int.cast_natCast]
      linarith only [mul_le_mul_of_nonneg_right hpm hpos,hh]
  rw [strip,seg,Measure.restrict_apply measurableSet_Icc.compl]
  exact measure_mono_null (Set.inter_subset_inter_right _ sub)
    (by rw [Set.compl_inter_self,measure_empty])

theorem withAtom_feasible {m : ℕ} (a : Fin m → ℕ) {h : ℝ} (hh : (m:ℝ)*h=1)
    (hpos : 0 ≤ h) (u b : ℝ≥0)
    (check : ∀ i : Fin m, (1:ℝ) ≤
      b*b*(min (row a i) (row a (i.val+1)):ℕ)*h+(b:ℝ)*u*(a i)) :
    Feasible (withAtom a h u b) := by
  refine ⟨?_,combined a hh hpos u b check⟩
  have h := support_base a hh hpos (r:=0) (fun _ _ ↦ by positivity)
  simp [withAtom,h]

end SparseRulers.Profiles
#print axioms SparseRulers.Profiles.withAtom_feasible
