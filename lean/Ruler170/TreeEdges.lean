module

public import Ruler170.TreeWindows

/-!
# Which side to use at the edge of a target

The same approach reads a window times a polynomial. All the
closed initial intervals of a step objective can be read from
one and the same side, even with coefficients of mixed sign.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Branches.Trees
open Ruler170.Borel Harmonic Bernstein

open Filter
open scoped Topology

def Direct (f : Test) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1, ∃ F, Side x F ∧ Tendsto f.val F (𝓝 (f.val x))

variable {f : Test} {x t l r : ℝ} {F : Filter ℝ}

theorem Direct.above (p : Direct f) : FromAbove f := by
  intro x hx
  obtain ⟨G,h,u⟩ := p x hx
  exact ⟨G,h,_,u,le_rfl⟩

theorem Direct.neg (p : Direct f) : Direct (-f) := by
  intro x hx
  obtain ⟨G,h,u⟩ := p x hx
  exact ⟨G,h,u.neg⟩

theorem read_window {S : Set ℝ} {g : ℝ → ℝ} (k : Continuous g) (e : Side x F)
    (a : ∀ᶠ y in F, y ∈ S ↔ x ∈ S) : Tendsto (S.indicator g) F (𝓝 (S.indicator g x)) := by
  by_cases h : x ∈ S
  · rw [indicator_of_mem h]
    apply ((k.tendsto x).mono_left e.le).congr'
    filter_upwards [a] with y u using (indicator_of_mem (u.mpr h) g).symm
  rw [indicator_of_notMem h]
  apply tendsto_const_nhds.congr'
  filter_upwards [a] with y u using (indicator_of_notMem (mt u.mp h) g).symm

theorem Side.open_left (hx : x ∈ Icc (0:ℝ) 1) (b : t < 1) :
    ∃ G, Side x G ∧ ∀ᶠ y in G, y ∈ Ico 0 t ↔ x ∈ Ico 0 t := by
  rcases lt_trichotomy x t with lt|rfl|gt
  · obtain ⟨G,h⟩ := Side.some hx
    refine ⟨G,h,?_⟩
    filter_upwards [h.inner hx,h.le (gt_mem_nhds lt)] with y u v
    exact iff_of_true ⟨u.1.le,v⟩ ⟨hx.1,lt⟩
  · refine ⟨𝓝[>] x,Or.inr ⟨b,rfl⟩,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y u
    exact iff_of_false (fun a ↦ (not_le_of_gt a.2) (le_of_lt u)) (fun a ↦ lt_irrefl _ a.2)
  obtain ⟨G,h⟩ := Side.some hx
  refine ⟨G,h,?_⟩
  filter_upwards [h.le (lt_mem_nhds gt)] with y u
  exact iff_of_false (fun a ↦ (not_le_of_gt a.2) (le_of_lt u)) (fun a ↦ (not_le_of_gt a.2) gt.le)

theorem left_read (b : t < 1) : Direct (left t) := by
  intro x hx
  obtain ⟨G,h,E⟩ := Side.open_left hx b
  exact ⟨G,h,read_window continuous_const h E⟩

theorem right_read (b : t < 1) : Direct (right t) := by
  intro x hx
  obtain ⟨G,h,E⟩ : ∃ G, Side x G ∧ ∀ᶠ y in G, y ∈ Ioc (1-t) 1 ↔ x ∈ Ioc (1-t) 1 := by
    rcases lt_trichotomy x (1-t) with lt|eq|gt
    · obtain ⟨G,h⟩ := Side.some hx
      refine ⟨G,h,?_⟩
      filter_upwards [h.le (gt_mem_nhds lt)] with y u
      exact iff_of_false (fun a ↦ (not_le_of_gt a.1) (le_of_lt u)) (fun a ↦ (not_le_of_gt a.1) lt.le)
    · subst x
      refine ⟨𝓝[<] (1-t),Or.inl ⟨by linarith,rfl⟩,?_⟩
      filter_upwards [self_mem_nhdsWithin] with y u
      exact iff_of_false (fun a ↦ (not_le_of_gt a.1) (le_of_lt u)) (fun a ↦ lt_irrefl _ a.1)
    obtain ⟨G,h⟩ := Side.some hx
    refine ⟨G,h,?_⟩
    filter_upwards [h.inner hx,h.le (lt_mem_nhds gt)] with y u v
    exact iff_of_true ⟨v,u.2.le⟩ ⟨gt,hx.2⟩
  exact ⟨G,h,read_window continuous_const h E⟩

theorem closed_read (lo : 0 ≤ l) (hi : r ≤ 1) (b : l < r) : Direct (closed l r) := by
  intro x hx
  by_cases a : x ∈ Icc l r
  · rcases lt_or_eq_of_le a.1 with h|rfl
    · have e : Side x (𝓝[<] x) := Or.inl ⟨lo.trans_lt h,rfl⟩
      refine ⟨_,e,read_window continuous_const e ?_⟩
      filter_upwards [self_mem_nhdsWithin,e.le (lt_mem_nhds h)] with y u v
      exact iff_of_true ⟨le_of_lt v,(le_of_lt u).trans a.2⟩ a
    have e : Side l (𝓝[>] l) := Or.inr ⟨b.trans_le hi,rfl⟩
    refine ⟨_,e,read_window continuous_const e ?_⟩
    filter_upwards [self_mem_nhdsWithin,e.le (gt_mem_nhds b)] with y u v
    exact iff_of_true ⟨le_of_lt u,le_of_lt v⟩ a
  obtain ⟨G,h⟩ := Side.some hx
  refine ⟨G,h,read_window continuous_const h ?_⟩
  filter_upwards [h.le (isClosed_Icc.isOpen_compl.mem_nhds a)] with y u using iff_of_false u a

theorem prefixes (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ G, Side x G ∧ ∀ t : ℝ, 0 < t →
      Tendsto (closed 0 t).val G (𝓝 ((closed 0 t).val x)) := by
  rcases lt_or_eq_of_le hx.1 with a|rfl
  · have h : Side x (𝓝[<] x) := Or.inl ⟨a,rfl⟩
    refine ⟨_,h,fun t _ ↦ read_window continuous_const h ?_⟩
    rcases le_or_gt x t with l|r
    · filter_upwards [self_mem_nhdsWithin,h.inner hx] with y u v
      exact iff_of_true ⟨v.1.le,(le_of_lt u).trans l⟩ ⟨hx.1,l⟩
    filter_upwards [h.le (lt_mem_nhds r)] with y u
    exact iff_of_false (fun b ↦ (not_le_of_gt u) b.2) (fun b ↦ (not_le_of_gt r) b.2)
  have h : Side 0 (𝓝[>] 0) := Or.inr ⟨zero_lt_one,rfl⟩
  refine ⟨_,h,fun t b ↦ read_window continuous_const h ?_⟩
  filter_upwards [self_mem_nhdsWithin,h.le (gt_mem_nhds b)] with y u v
  exact iff_of_true ⟨le_of_lt u,le_of_lt v⟩ ⟨le_rfl,b.le⟩

theorem steps_read {v : ℝ} (a : 0 < t) (b : 0 < r) :
    Direct (closed 0 t - v • closed 0 r) := by
  intro x hx
  obtain ⟨G,h,H⟩ := prefixes hx
  exact ⟨_,h,(H t a).sub ((H r b).const_mul v)⟩

theorem polynomial_read (a : t < 1) (g : ℝ → ℝ) (c : Continuous g)
    (e : f.val = (Ico 0 t).indicator g) : Direct f := by
  intro x hx
  obtain ⟨G,h,H⟩ := Side.open_left hx a
  rw [e]
  exact ⟨_,h,read_window c h H⟩

end Ruler170.Branches.Trees
