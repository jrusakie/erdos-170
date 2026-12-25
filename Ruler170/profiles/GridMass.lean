module

public import Profiles.GridChoice
public import Profiles.DiscreteFloor
public import Profiles.Alternative
import all IntegerSeries

/-!
# An upper bound on the infimum of feasible masses from one integer row

This is the histogram construction of the anonymous author, here used
on its own with no identification of the infimum with a ruler constant.
-/
@[expose] public section
open Finset MeasureTheory SparseRulers SparseRulers.Reference
open SparseRulers.IntegerSeries
open Erdos170
namespace Ruler170.FiniteBound

noncomputable abbrev C : ℝ := sInf feasibleMasses

theorem any_mass (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : Feasible μ) :
    C ≤ μ.real (Set.Icc 0 1) := by
  apply csInf_le _ (show μ.real (Set.Icc 0 1) ∈ feasibleMasses from ⟨μ,by infer_instance,hμ,rfl⟩)
  refine ⟨0,fun _ ⟨_,_,_,e⟩ ↦ ?_⟩
  rw [←e]
  exact measureReal_nonneg

theorem simple : C ≤ 7/3 := by
  have h : IsRuler 6 {0,1,4,6} := by
    refine ⟨?_,?_⟩
    · simp
    · intro d hd h6
      interval_cases d <;> decide
  obtain ⟨μ,hm,hf,hc⟩ := measure_of_ruler (by decide : 0<6) h
  apply (any_mass μ hf).trans (hc.trans ?_)
  rw [show ({0,1,4,6} : Finset ℕ).card = 4 from rfl]
  norm_num
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7), Real.sqrt_nonneg 7]

theorem rows {m k K b : ℕ} (hm : 0 < m) (hk : k < m) (hb : 0 < b)
    {a : Fin m → ℕ} (ha : a ∈ finAntidiagonal m K)
    (hl : ∀ d, d ≤ k → b ≤ lag a d) :
    C ≤ K/Real.sqrt ((m:ℝ)*b)+2*Real.sqrt (1-(k:ℝ)/m) := by
  let f (z : Copies a) := z.1.val
  have pos (d : ℕ) (hd : d ≤ k) : b ≤ Histogram.multiplicity f d :=
    (hl d hd).trans (row_le_pairs a d)
  have both (d : ℤ) (lo : -(k:ℤ) ≤ d) (hi : d ≤ k) : b ≤ Histogram.multiplicity f d := by
    by_cases h : 0 ≤ d
    · simpa only [Int.toNat_of_nonneg h] using pos d.toNat (by omega)
    rw [← Histogram.multiplicity_neg]
    simpa only [Int.toNat_of_nonneg (show 0 ≤ -d by omega)] using pos (-d).toNat (by omega)
  obtain ⟨μ,hμ,hf,h⟩ := Histogram.grid_measure hm hk hb f (fun p ↦ p.1.isLt) both
  have hc : Fintype.card (Copies a)=K := by
    simpa only [Fintype.card_sigma,Fintype.card_fin] using mem_finAntidiagonal.mp ha
  rw [hc] at h
  exact (any_mass μ hf).trans h

theorem grid_upper {t : ℕ} (ht : 2 ≤ t) :
    C ≤ 1/Real.sqrt (coefficient t)+2*Real.sqrt ((2*(t:ℝ)-1)/(t:ℝ)^3) := by
  let k := t^3-2*t+1
  let f (a : Fin (t^3) → ℕ) := (range (k+1)).inf' nonempty_range_add_one (lag a)
  have hm := cube ht
  have ht0 : 0<t := by omega
  have hne : (finAntidiagonal (t^3) (t^4)).Nonempty := by
    exact ⟨fun _ ↦ t,by simp [pow_succ]⟩
  obtain ⟨a,ha,he⟩ := exists_mem_eq_sup _ hne f
  have low (d : ℕ) (hd : d ≤ k) : count t ≤ lag a d :=
    he.trans_le (inf'_le _ (mem_range.mpr (Nat.lt_succ_of_le hd)))
  have ub := rows (by positivity) (show k<t^3 by unfold k; omega) (positive ht) ha low
  have ht' : 0<(t:ℝ) := by positivity
  have hk : (k:ℝ)=(t:ℝ)^3-2*t+1 := by simp [k,Nat.cast_sub hm]
  have hr : Real.sqrt (coefficient t) = Real.sqrt ((t:ℝ)^3*count t)/(t:ℝ)^4 := by
    rw [count_eq ht0,show (count t:ℝ)/(t:ℝ)^5=(t:ℝ)^3*count t/((t:ℝ)^4)^2 by
      field_simp, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  have heq : 1-(k:ℝ)/(t:ℝ)^3=(2*(t:ℝ)-1)/(t:ℝ)^3 := by rw [hk]; field_simp; ring
  rw [hr,one_div_div,← heq]
  simpa only [Nat.cast_pow] using ub

theorem grid_lower {t : ℕ} (ht : 2 ≤ t) :
    Real.sqrt (((1-1/(t:ℝ))^2/(1+1/(t:ℝ)))/coefficient t) ≤ C := by
  have h0 : 0 ≤ C :=
    ge_of_tendsto via_profiles (Filter.Eventually.of_forall fun _ ↦ by positivity)
  have hz : 0<coefficient t := by
    rw [count_eq (by omega : 0<t)]
    have := positive ht
    positivity
  exact Real.sqrt_le_iff.mpr ⟨h0,(div_le_iff₀ hz).mpr (by
    rw [mul_comm]; exact limit_floor via_profiles ht)⟩

end Ruler170.FiniteBound
#print axioms Ruler170.FiniteBound.grid_upper
#print axioms Ruler170.FiniteBound.grid_lower
