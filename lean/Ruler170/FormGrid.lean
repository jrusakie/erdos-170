module

public import Ruler170.FormApply

/-!
# The padded interval and the actual normalized cells

The coarse window for the left endpoint would not suffice to
justify the padding. Use the sharper localization of the solution
already obtained from the reference equations.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares

def mesh := Icc Spectral.origin (Spectral.origin+1416*dx)

structure Frame (f : ℝ → ℝ) : Prop where
  signal : Signal f
  off : ∀ x ∉ mesh, f x = 0

variable {f g : ℝ → ℝ} {a : ℝ}

theorem Frame.add (u : Frame f) (v : Frame g) : Frame (f+g) :=
  ⟨Shares.plus u.signal v.signal,fun x e ↦ by
    rw [Pi.add_apply,u.off x e,v.off x e,add_zero]⟩

theorem Frame.sub (u : Frame f) (v : Frame g) : Frame (f-g) :=
  ⟨u.signal.sub v.signal,fun x e ↦ by
    rw [Pi.sub_apply,u.off x e,v.off x e,sub_zero]⟩

theorem Frame.smul (u : Frame f) (c : ℝ) : Frame (c • f) :=
  ⟨scaled _ u.signal,fun x e ↦ by rw [Pi.smul_apply,smul_eq_mul,u.off _ e,mul_zero]⟩

theorem Frame.zero : Frame 0 :=
  ⟨⟨Good.const 0,integrable_zero _ _ _⟩,fun _ _ ↦ rfl⟩

theorem Frame.sum {ι : Type} {s : Finset ι} {F : ι → ℝ → ℝ}
    (h : ∀ i, Frame (F i)) : Frame (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Frame.zero
  | @insert i t hi e => rw [Finset.sum_insert hi]; exact (h i).add e

theorem dot_sum {ι : Type} {s : Finset ι} {F : ι → ℝ → ℝ}
    (a : Signal f) (h : ∀ i, Signal (F i)) :
    dot f (∑ i ∈ s, F i) = ∑ i ∈ s, dot f (F i) := by
  simp only [dot,Finset.sum_apply,Finset.mul_sum]
  exact integral_finsetSum _ fun i _ ↦ prod a (h i)

theorem padded {b : ℝ} (l : 0.16019716 ≤ b) : Icc (b-0.055) 1.055 ⊆ mesh := by
  have E : Spectral.origin ≤ 0.16019716-0.055 := by
    norm_num [Spectral.origin,dx,Stationary.b₀]
  have F : 1.055 ≤ Spectral.origin+1416*dx := by
    norm_num [Spectral.origin,dx,Stationary.b₀]
  exact Icc_subset_Icc (E.trans (sub_le_sub l le_rfl)) F

theorem fit (i : Cell) : cell i ⊆ mesh := by
  have l : (0:ℝ) ≤ i.val := by positivity
  have h : (i.val:ℝ) + 1 ≤ 1416 := by exact_mod_cast i.isLt
  intro x hx
  exact ⟨(le_add_of_nonneg_right (mul_nonneg l dx_pos.le)).trans hx.1.le,
    hx.2.le.trans (add_le_add_right (mul_le_mul_of_nonneg_right h dx_pos.le) _)⟩

def unit (i : Cell) := (cell i).indicator (fun _ ↦ (1:ℝ) / √dx)

theorem unit_frame (i : Cell) : Frame (unit i) := by
  have b : volume (cell i) ≠ ⊤ := (measure_mono (fit i)).trans_lt isCompact_Icc.measure_lt_top |>.ne
  refine ⟨⟨⟨measurable_const.indicator measurableSet_Ioo,|1/√dx|,fun t ↦ ?_⟩,
      (integrableOn_const b).integrable_indicator measurableSet_Ioo⟩,
    fun x e ↦ indicator_of_notMem (fun a ↦ e (fit i a)) _⟩
  by_cases a : t ∈ cell i
  · rw [unit,indicator_of_mem a]
  rw [unit,indicator_of_notMem a,abs_zero]
  exact abs_nonneg _

end Ruler170.Forms
#print axioms Ruler170.Forms.padded
