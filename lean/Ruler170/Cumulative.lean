module

public import MeasureGrid

/-!
# Rounding without loss on the total mass

The error in a sum over any interval of indices has absolute value
at most one. A shifted rectangular window, clipped to a finite range,
is still an interval. This controls the two mixed correlation terms.
-/

@[expose] public section
open Finset
noncomputable section

namespace Ruler170.Balanced

def total (z : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, z i
def rounded (z : ℕ → ℝ) (i : ℕ) : ℕ := ⌊total z (i+1)⌋₊ - ⌊total z i⌋₊
def err (z : ℕ → ℝ) (i : ℕ) := (rounded z i : ℝ) - z i
def bar (t a i : ℕ) : ℝ := if a ≤ i ∧ i < a+t then 1 else 0

section
variable {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i)
include hz

theorem cumulative (n : ℕ) : ∑ i ∈ range n, rounded z i = ⌊total z n⌋₊ := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [sum_range_succ,ih,rounded]
    apply Nat.add_sub_of_le
    exact Nat.floor_mono (by rw [total,total,sum_range_succ]; exact le_add_of_nonneg_right (hz n))

theorem exact_mass {n k : ℕ} (h : ∑ i ∈ range n, z i = (k:ℝ)) :
    ∑ i ∈ range n, rounded z i = k := by
  rw [cumulative hz,total,h,Nat.floor_natCast]

theorem prefix_error (n : ℕ) :
    -1 ≤ ∑ i ∈ range n, err z i ∧ ∑ i ∈ range n, err z i ≤ 0 := by
  have E : ∑ i ∈ range n, err z i = (⌊total z n⌋₊:ℝ) - total z n := by
    simp only [err,sum_sub_distrib,← Nat.cast_sum,cumulative hz]
    rfl
  rw [E]
  exact ⟨by linarith only [Nat.lt_floor_add_one (total z n)],
    sub_nonpos.mpr (Nat.floor_le (sum_nonneg fun i _ => hz i))⟩

theorem interval_error (u v : ℕ) : |∑ i ∈ Ico u v, err z i| ≤ 1 := by
  rcases le_total u v with h|h
  · have H := sum_range_add_sum_Ico (err z) h
    apply abs_le.mpr
    constructor <;> linarith only [H,prefix_error hz u,prefix_error hz v]
  simp [Ico_eq_empty_of_le h]

theorem single (i : ℕ) : |err z i| ≤ 1 := by
  simpa using interval_error hz i (i+1)

theorem rectangle_error (N t a u v : ℕ) :
    -1 ≤ ∑ i ∈ range N, err z (i+u) * bar t a (i+v) := by
  have eq : (range N).filter (fun i => a ≤ i+v ∧ i+v < a+t) =
      Ico (a-v) (min N (a+t-v)) := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  simp only [bar,mul_ite,mul_one,mul_zero,← sum_filter,eq]
  rw [sum_Ico_add']
  exact (abs_le.mp (interval_error hz _ _)).1

end

theorem bar_zero (t a i : ℕ) : 0 ≤ bar t a i := by unfold bar; split <;> norm_num

theorem bar_one (t a i : ℕ) : bar t a i ≤ 1 := by unfold bar; split <;> norm_num

theorem bar_sum {a s : ℕ} (ha : a ≤ s) (t : ℕ) :
    ∑ i ∈ range (s+t), bar t a i = t := by
  have eq : (range (s+t)).filter (fun i => a ≤ i ∧ i < a+t) = Ico a (a+t) := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  simp only [bar,sum_boole,eq,Nat.card_Ico,add_tsub_cancel_left]

end Ruler170.Balanced
#print axioms Ruler170.Balanced.rectangle_error
