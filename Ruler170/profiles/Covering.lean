module

public import Profiles.Empirical
public import Profiles.Pairs
public import Mathlib.Topology.MetricSpace.Thickening

/-! # The pair measure covers any fixed closed neighborhood -/
@[expose] public section
open Finset MeasureTheory
open scoped ENNReal NNReal Classical
namespace SparseRulers.Profiles
open Ruler170.Pairs
noncomputable def location (n : ℕ) (p : ℕ × ℕ) : ℝ := (p.1:ℝ)/n - (p.2:ℝ)/n

theorem empirical_pairs {n : ℕ} (A : Finset ℕ)
    {E : Set ℝ} (hE : MeasurableSet E) :
    diff (empirical n A : Measure ℝ) E =
      ∑ p ∈ A ×ˢ A, ENNReal.ofReal (1/(n:ℝ)) * E.indicator (fun _ ↦ (1:ℝ≥0∞)) (location n p) := by
  let c := Real.toNNReal (1/Real.sqrt n)
  have hc : ENNReal.ofReal (1/(n:ℝ)) = (c:ℝ≥0∞) * c := by
    change ENNReal.ofReal _ = ENNReal.ofReal (1 / Real.sqrt n) * ENNReal.ofReal (1 / Real.sqrt n)
    rw [←ENNReal.ofReal_mul (by positivity),
      one_div,one_div,←mul_inv,←sq,Real.sq_sqrt (by positivity)]
  rw [disintegrate _ hE]
  let m := ∑ x ∈ A, Measure.dirac ((x:ℝ)/n)
  change (∫⁻ x, ((c:ℝ≥0∞) • m) ((fun y ↦ x-y) ⁻¹' E) ∂((c:ℝ≥0∞) • m)) = _
  unfold m
  rw [lintegral_smul_measure,lintegral_finsetSum_measure,smul_eq_mul,mul_sum,sum_product]
  apply sum_congr rfl
  intro i _
  rw [lintegral_dirac,smul_apply,smul_eq_mul,sum_apply,←mul_assoc,hc,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [Measure.dirac_apply]
  by_cases h : (i:ℝ)/n - (j:ℝ)/n ∈ E <;> simp [location, Set.indicator,h]

theorem signed {n : ℕ} (hn : 0 < n) {A : Finset ℕ} (ha : IsRuler n A)
    (d : ℤ) (hl : -(n:ℤ) ≤ d) (hu : d ≤ n) :
    ∃ p ∈ A ×ˢ A, location n p = (d:ℝ)/n := by
  have pos (j : ℕ) (hj : j ≤ n) : ∃ a ∈ A, a+j ∈ A := by
    rcases Nat.eq_zero_or_pos j with rfl|h
    · obtain ⟨x,hx,_⟩ := ha.2 n hn le_rfl
      exact ⟨x,hx,by simpa⟩
    exact ha.2 j h hj
  cases d with
  | ofNat d =>
    obtain ⟨x,hx,hx'⟩ := pos d (Int.ofNat_le.mp hu)
    exact ⟨(x+d,x),mem_product.mpr ⟨hx',hx⟩,by simp [location,add_div]⟩
  | negSucc d =>
    obtain ⟨x,hx,hx'⟩ := pos (d+1) (by omega)
    exact ⟨(x,x+(d+1)),mem_product.mpr ⟨hx,hx'⟩,by
      simp only [location,Int.cast_negSucc,Nat.cast_add,Nat.cast_one]
      ring⟩

theorem nearby {n : ℕ} (hn : 0 < n) {A : Finset ℕ} (ha : IsRuler n A)
    (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    ∃ p ∈ A ×ˢ A, location n p ≤ x ∧ x ≤ location n p + 1/n := by
  let d := ⌊x*n⌋
  have hl : -(n:ℤ) ≤ d := Int.le_floor.mpr (by
    simp only [Int.cast_neg,Int.cast_natCast]
    nlinarith [hx.1,Nat.cast_nonneg (α:=ℝ) n])
  have hu : d ≤ n := by
    have hh := Int.floor_le (x*(n:ℝ))
    have h' : (d:ℝ) ≤ n := by
      unfold d
      nlinarith [hx.2,Nat.cast_nonneg (α:=ℝ) n]
    exact_mod_cast h'
  obtain ⟨p,hp,e⟩ := signed hn ha d hl hu
  refine ⟨p,hp,?_⟩
  rw [e,←add_div]
  exact ⟨(div_le_iff₀ (by positivity)).mpr (Int.floor_le _),
    (le_div_iff₀ (by positivity)).mpr (Int.lt_floor_add_one _).le⟩

theorem covered_set {n : ℕ} (hn : 0 < n) {A : Finset ℕ} (ha : IsRuler n A)
    (K : Set ℝ) {δ : ℝ} (hd : 1/(n:ℝ) ≤ δ) :
    volume (K ∩ Set.Icc (-1:ℝ) 1) ≤
      diff (empirical n A : Measure ℝ) (Metric.cthickening δ K) := by
  let E := Metric.cthickening δ K
  let J (p : ℕ × ℕ) := if location n p ∈ E then
    Set.Icc (location n p) (location n p + 1/n) else ∅
  have cover : K ∩ Set.Icc (-1:ℝ) 1 ⊆ ⋃ p ∈ A ×ˢ A, J p := by
    intro x hx
    obtain ⟨p,hp,hl,hu⟩ := nearby hn ha x hx.2
    have hin : location n p ∈ E := Metric.mem_cthickening_of_dist_le _ x _ _ hx.1 (by
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hl)]; linarith)
    exact Set.mem_iUnion₂.mpr ⟨p,hp,by unfold J; rw [ite_eq_left hin]; exact ⟨hl,hu⟩⟩
  rw [empirical_pairs _ Metric.isClosed_cthickening.measurableSet]
  apply (measure_mono cover).trans
  apply (measure_biUnion_finset_le _ J).trans
  exact sum_le_sum fun p _ ↦ by
    change volume (J p) ≤ ENNReal.ofReal _ * E.indicator _ _
    by_cases h : location n p ∈ E
    · simp [J,h,Real.volume_Icc]
    · simp [J,h]

end SparseRulers.Profiles
#print axioms SparseRulers.Profiles.covered_set
