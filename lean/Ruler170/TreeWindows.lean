module

public import Ruler170.TreeSides

/-!
# Endpoint conventions for retained inequalities

A positive lower bound uses the two half-open ends. An upper
bound uses a closed window. In these signs the source has
both required traces, at every edge including a shared cut.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Branches.Trees
open Ruler170.Borel Harmonic Bernstein

open Filter
open scoped Topology

namespace Side
variable {x : ℝ} {F : Filter ℝ}

theorem less (h : Side x F) (t : ℝ) : Iio t ∈ F ∨ Ioi t ∈ F := by
  rcases lt_trichotomy x t with lt|rfl|gt
  · exact Or.inl (h.le (gt_mem_nhds lt))
  · rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact Or.inl self_mem_nhdsWithin
    exact Or.inr self_mem_nhdsWithin
  exact Or.inr (h.le (lt_mem_nhds gt))

theorem left (h : Side x F) (e : x ∈ Icc (0:ℝ) 1) (t : ℝ) :
    Ico 0 t ∈ F ∨ (Ico 0 t)ᶜ ∈ F := by
  rcases h.less t with l|r
  · exact Or.inl (by filter_upwards [h.inner e,l] with y a b using ⟨a.1.le,b⟩)
  exact Or.inr (by filter_upwards [r] with y a using fun b ↦ (not_le_of_gt b.2) (le_of_lt a))

theorem right (h : Side x F) (e : x ∈ Icc (0:ℝ) 1) (t : ℝ) :
    Ioc t 1 ∈ F ∨ (Ioc t 1)ᶜ ∈ F := by
  rcases h.less t with l|r
  · exact Or.inr (by filter_upwards [l] with y a using fun b ↦ (not_le_of_gt b.1) (le_of_lt a))
  exact Or.inl (by filter_upwards [h.inner e,r] with y a b using ⟨b,a.2.le⟩)

theorem closed (h : Side x F) (l r : ℝ) : Icc l r ∈ F ∨ (Icc l r)ᶜ ∈ F := by
  rcases h.less l with a|a
  · exact Or.inr (by filter_upwards [a] with y b using fun c ↦ (not_le_of_gt b) c.1)
  rcases h.less r with b|b
  · exact Or.inl (by filter_upwards [a,b] with y u v using ⟨le_of_lt u,le_of_lt v⟩)
  exact Or.inr (by filter_upwards [b] with y c using fun d ↦ (not_le_of_gt c) d.2)

end Side

theorem in_window {S : Set ℝ} {m : MeasurableSet S} {F : Filter ℝ} (h : S ∈ F) :
    Tendsto (window S m).val F (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with t ht using (indicator_of_mem ht (fun _ : ℝ ↦ (1:ℝ))).symm

theorem off_window {S : Set ℝ} {m : MeasurableSet S} {F : Filter ℝ} (h : Sᶜ ∈ F) :
    Tendsto (window S m).val F (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with t ht using (indicator_of_notMem ht (fun _ : ℝ ↦ (1:ℝ))).symm

theorem positive_window {S : Set ℝ} {m : MeasurableSet S}
    (loc : ∀ x ∈ Icc (0:ℝ) 1, ∀ F, Side x F → (S ∈ F ∨ Sᶜ ∈ F) ∧ (x ∈ S → S ∈ F)) :
    FromBelow (window S m) := by
  intro x hx F h
  obtain ⟨k,s⟩ := loc x hx F h
  by_cases a : x ∈ S
  · exact ⟨1,in_window (s a),(indicator_of_mem a (fun _ : ℝ ↦ (1:ℝ))).le⟩
  rcases k with e|e
  · exact ⟨1,in_window e,(indicator_of_notMem a (fun _ : ℝ ↦ (1:ℝ))).le.trans zero_le_one⟩
  exact ⟨0,off_window e,(indicator_of_notMem a (fun _ : ℝ ↦ (1:ℝ))).le⟩

theorem left_source (t : ℝ) : FromBelow (left t) := by
  apply positive_window
  intro x hx F h
  refine ⟨h.left hx t,fun a ↦ ?_⟩
  filter_upwards [h.inner hx,h.le (gt_mem_nhds a.2)] with y b c using ⟨b.1.le,c⟩

theorem right_source (t : ℝ) : FromBelow (right t) := by
  apply positive_window
  intro x hx F h
  refine ⟨h.right hx _,fun a ↦ ?_⟩
  filter_upwards [h.inner hx,h.le (lt_mem_nhds a.1)] with y b c using ⟨c,b.2.le⟩

theorem closed_source (l r : ℝ) : FromBelow (-closed l r) := by
  intro x _hx F h
  by_cases a : x ∈ Icc l r
  · rcases h.closed l r with e|e
    · exact ⟨-1,(in_window e).neg,neg_le_neg (indicator_of_mem a (fun _ : ℝ ↦ (1:ℝ))).ge⟩
    exact ⟨-0,(off_window e).neg,neg_le_neg (zero_le_one.trans (indicator_of_mem a (fun _ : ℝ ↦ (1:ℝ))).ge)⟩
  have E := h.le (isClosed_Icc.isOpen_compl.mem_nhds a)
  exact ⟨-0,(off_window E).neg,neg_le_neg (indicator_of_notMem a (fun _ : ℝ ↦ (1:ℝ))).ge⟩

end Ruler170.Branches.Trees
