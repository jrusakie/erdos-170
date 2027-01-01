module

public import Ruler170.TreeFacts

/-!
# Traces through a finite set of cuts

At an interior point either side may be used. At the two endpoints
only the approach from inside the interval is available. The target
chooses one such side. The sources must work on both available sides.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Branches.Trees
open Ruler170.Borel Harmonic Bernstein

open Filter
open scoped Topology

def Side (x : ℝ) (F : Filter ℝ) : Prop :=
  (0 < x ∧ F = 𝓝[<] x) ∨ (x < 1 ∧ F = 𝓝[>] x)

def FromBelow (f : Test) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1, ∀ F, Side x F →
    ∃ a : ℝ, Tendsto f.val F (𝓝 a) ∧ f.val x ≤ a

def FromAbove (f : Test) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1, ∃ F, Side x F ∧
    ∃ a : ℝ, Tendsto f.val F (𝓝 a) ∧ a ≤ f.val x

namespace Side
variable {x : ℝ} {F : Filter ℝ}

theorem some (_h : x ∈ Icc (0:ℝ) 1) : ∃ F, Side x F := by
  rcases le_or_gt x 0 with l|r
  · exact ⟨_,Or.inr ⟨by linarith,rfl⟩⟩
  exact ⟨_,Or.inl ⟨r,rfl⟩⟩

theorem le (h : Side x F) : F ≤ 𝓝 x := by
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact nhdsWithin_le_nhds

theorem inner (h : Side x F) (e : x ∈ Icc (0:ℝ) 1) : Ioo (0:ℝ) 1 ∈ F := by
  rcases h with ⟨a,rfl⟩|⟨a,rfl⟩
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds a)]
      with t u v using ⟨v,lt_of_lt_of_le u e.2⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds a)]
    with t u v using ⟨lt_of_le_of_lt e.1 u,v⟩

theorem seq (h : Side x F) (e : x ∈ Icc (0:ℝ) 1) {O : Set ℝ}
    (cut : (Ioo (0:ℝ) 1 \ O).Finite) : ∃ u : ℕ → ℝ, (∀ n, u n ∈ O) ∧ Tendsto u atTop F := by
  have : F.NeBot := by rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> infer_instance
  have : F.IsCountablyGenerated := by rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> infer_instance
  have q : F ≤ 𝓝[≠] x := by
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact nhdsWithin_mono _ (fun _ a ↦ ne_of_lt a)
    exact nhdsWithin_mono _ (fun _ a ↦ ne_of_gt a)
  have m : O ∈ F := by
    filter_upwards [h.inner e,(q.trans (nhdsNE_le_cofinite x)) cut.compl_mem_cofinite] with y a b
    exact by_contra fun c ↦ b ⟨a,c⟩
  obtain ⟨v,H⟩ := Filter.exists_seq_tendsto F
  obtain ⟨N,s⟩ := eventually_atTop.1 (H.eventually (show ∀ᶠ t in F, t ∈ O from m))
  exact ⟨fun n ↦ v (n+N),fun n ↦ s _ (Nat.le_add_left _ _),H.comp (tendsto_add_atTop_nat N)⟩

end Side

theorem trace {O : Set ℝ} {ι : Type} {f : Test} {A : ι → Test}
    (cut : (Ioo (0:ℝ) 1 \ O).Finite) (goal : FromAbove f) (rows : ∀ i, FromBelow (A i)) :
    Trace O f A := by
  intro x hx
  obtain ⟨F,h,a,H,L⟩ := goal x hx
  obtain ⟨u,inO,U⟩ := h.seq hx cut
  choose v T R using fun i ↦ rows i x hx F h
  exact ⟨u,a,v,inO,H.comp U,L,fun i ↦ ⟨(T i).comp U,R i⟩⟩

variable {f g : Test}

theorem smooth_source (c : Continuous f.val) : FromBelow f :=
  fun x _ _ h ↦ ⟨_,(c.tendsto x).mono_left h.le,le_rfl⟩

theorem smooth_goal (c : Continuous f.val) : FromAbove f := by
  intro x hx
  obtain ⟨F,h⟩ := Side.some hx
  exact ⟨F,h,_,(c.tendsto x).mono_left h.le,le_rfl⟩

theorem FromBelow.add (p : FromBelow f) (q : FromBelow g) : FromBelow (f + g) := by
  intro x hx F h
  obtain ⟨a,H,L⟩ := p x hx F h
  obtain ⟨b,K,R⟩ := q x hx F h
  exact ⟨a+b,H.add K,add_le_add L R⟩

theorem FromBelow.smul (p : FromBelow f) {t : ℝ} (ht : 0 ≤ t) : FromBelow (t • f) := by
  intro x hx F h
  obtain ⟨a,H,L⟩ := p x hx F h
  exact ⟨t*a,H.const_mul t,mul_le_mul_of_nonneg_left L ht⟩

theorem zero_source : FromBelow 0 := smooth_source continuous_const
theorem zero_goal : FromAbove 0 := smooth_goal continuous_const

end Ruler170.Branches.Trees
