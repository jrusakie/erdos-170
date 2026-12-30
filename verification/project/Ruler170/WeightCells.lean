module

public import Ruler170.ReferenceMeasure
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Equal cells and a distinguished weight at the origin

The tail entries are indexed from zero. The cell of index i is open at
i / m and closed at (i+1) / m. The single point zero takes the first
entry, so the positive lag estimate will also hold at zero.
-/

@[expose] public section
open Real MeasureTheory Set
open Finset (range)
noncomputable section
namespace Ruler170.Weights

def edge (m i : ℕ) := (i:ℝ) / m
def cell (m i : ℕ) := Ioc (edge m i) (edge m (i+1))
def index (m : ℕ) (t : ℝ) := ⌈t * m⌉₊ - 1
def height (m : ℕ) (v : ℕ → ℕ) (t : ℝ) : ℝ := (v (index m t):ℝ) / m
def density (m : ℕ) (v : ℕ → ℕ) :=
  (Icc (0:ℝ) 1).indicator (height m v)

variable {m : ℕ} (hm : 0 < m)
include hm

theorem last : edge m m = 1 := div_self (by positivity)

theorem edge_le {i j : ℕ} (h : i ≤ j) : edge m i ≤ edge m j :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by exact_mod_cast hm.le)

theorem inside {i : ℕ} (hi : i < m) : cell m i ⊆ Icc (0:ℝ) 1 := by
  apply Ioc_subset_Icc_self.trans
  refine Icc_subset_Icc (by unfold edge; positivity) ?_
  exact (edge_le hm hi).trans_eq (last hm)

theorem index_lt {x : ℝ} (hx : x ≤ 1) : index m x < m := by
  have H : ⌈x*m⌉₊ ≤ m :=
    Nat.ceil_le.mpr ((mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (m:ℝ))).trans_eq
      (one_mul _))
  unfold index
  omega

theorem right_edge {x : ℝ} (hx : x ≤ 1) :
    x ≤ edge m (index m x+1) ∧ edge m (index m x+1) ≤ 1 := by
  have u := index_lt hm hx
  refine ⟨?_,(edge_le hm u).trans_eq (last hm)⟩
  apply (le_div_iff₀ (by positivity : (0:ℝ) < m)).mpr
  exact (Nat.le_ceil (x*m)).trans (Nat.cast_le.mpr (by unfold index; omega))

theorem index_of {i : ℕ} {x : ℝ} (hx : x ∈ cell m i) : index m x = i := by
  have H : ⌈x*m⌉₊ = i+1 := by
    rw [Nat.ceil_eq_iff (by omega),Nat.add_sub_cancel]
    exact ⟨(div_lt_iff₀ (by positivity : (0:ℝ) < m)).mp hx.1,
      (le_div_iff₀ (by positivity : (0:ℝ) < m)).mp hx.2⟩
  rw [index,H,Nat.add_sub_cancel]

theorem density_at (v : ℕ → ℕ) {i : ℕ} (hi : i < m) {x : ℝ} (hx : x ∈ cell m i) :
    density m v x = (v i:ℝ)/m := by
  rw [density,indicator_of_mem (inside hm hi hx),height,index_of hm hx]

omit hm in
theorem moved {i : ℕ} {x : ℝ} (hx : x ∈ cell m i) (k : ℕ) :
    x + edge m k ∈ cell m (i+k) := by
  have shift (j : ℕ) : edge m (j+k) = edge m j + edge m k := by
    simp [edge,add_div]
  rw [cell,shift,show i+k+1=i+1+k by omega,shift]
  exact ⟨add_lt_add_left hx.1 _,add_le_add_left hx.2 _⟩

theorem density_nonneg (v : ℕ → ℕ) (t : ℝ) : 0 ≤ density m v t := by
  by_cases h : t ∈ Icc (0:ℝ) 1
  · rw [density,indicator_of_mem h,height]
    positivity
  rw [density,indicator_of_notMem h]

theorem trial (v : ℕ → ℕ) (A : ℕ) : Profile.Trial ((A:ℝ)/m^2) (density m v) := by
  refine ⟨by positivity,⟨?_,?_,fun t h ↦ indicator_of_notMem h _⟩,density_nonneg hm v⟩
  · have H : Measurable (fun t : ℝ ↦ ⌈t*m⌉₊) :=
      (measurable_id.mul_const (m:ℝ)).nat_ceil
    have V : Measurable (fun j : ℕ ↦ (v (j-1):ℝ)/m) := measurable_of_countable _
    exact (V.comp H).indicator measurableSet_Icc
  refine ⟨((∑ i ∈ range m, v i : ℕ):ℝ)/m,fun t ↦ ?_⟩
  rw [abs_of_nonneg (density_nonneg hm v t)]
  by_cases h : t ∈ Icc (0:ℝ) 1
  · rw [density,indicator_of_mem h,height]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr (Finset.single_le_sum (f:=v) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (index_lt hm h.2)))
  rw [density,indicator_of_notMem h]
  positivity

theorem cells {f : ℝ → ℝ} (hf : Integrable f) (off : ∀ t, t ∉ Icc (0:ℝ) 1 → f t = 0) :
    (∫ x, f x) = ∑ i ∈ range m, ∫ x in cell m i, f x := by
  have H := intervalIntegral.sum_integral_adjacent_intervals (a := edge m) (n:=m)
    (fun _ _ ↦ hf.intervalIntegrable (μ:=volume) (a:=_) (b:=_))
  have C (i : ℕ) : (∫ x in edge m i..edge m (i+1), f x) = ∫ x in cell m i, f x :=
    intervalIntegral.integral_of_le (edge_le hm (Nat.le_succ i))
  rw [show edge m 0 = 0 by simp [edge],last hm,intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc,setIntegral_eq_integral_of_forall_compl_eq_zero off] at H
  simpa only [C] using H.symm

theorem constant (i : ℕ) (r : ℝ) : (∫ _ in cell m i, r) = r / m := by
  rw [cell,setIntegral_const,Real.volume_real_Ioc_of_le (edge_le hm (Nat.le_succ i)),
    smul_eq_mul,edge,edge]
  push_cast
  ring

end Ruler170.Weights
#print axioms Ruler170.Weights.cells
#print axioms Ruler170.Weights.trial
