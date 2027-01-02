module

public import Ruler170.LaplaceFourth

/-!
# Local use of angular covers for damped rows

A slice remembers both statements on the same pair of measures.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Harmonic.Laplace
open Ruler170.Branches Ruler170.Branches.Trees Ruler170.Branches.Trees.Turn SparseRulers

def Land (μ : Measure ℝ) [IsFiniteMeasure μ] (s : Slice) : Prop :=
  s.atom.Holds μ (fold μ) ∧ s.belt.Holds μ (fold μ)

def Known (μ : Measure ℝ) [IsFiniteMeasure μ] (L : List Slice) : Prop :=
  ∀ s ∈ L, Land μ s

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {s : Slice} {L : List Slice}

theorem Land.cons (h : Land μ s) (k : Known μ L) : Known μ (s::L) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|e
  · exact h
  exact k t e

theorem Land.only (h : Land μ s) : Known μ [s] := h.cons (by simp [Known])

theorem Land.split {k a b t : ℕ} (h : Land μ ⟨k,a,b⟩) (l : a ≤ t) (u : t ≤ b) :
    Land μ ⟨k,a,t⟩ ∨ Land μ ⟨k,t,b⟩ := by
  obtain ⟨x,p,r⟩ := h.1
  obtain ⟨v,w⟩ := (Slice.contains (s := ⟨k,a,b⟩) (l.trans u)).mp r
  rcases le_total x ((t:ℝ)/1000) with z|z
  · exact Or.inl ⟨⟨x,p,(Slice.contains (s := ⟨k,a,t⟩) l).mpr ⟨v,z⟩⟩,h.2⟩
  exact Or.inr ⟨⟨x,p,(Slice.contains (s := ⟨k,t,b⟩) u).mpr ⟨z,w⟩⟩,h.2⟩

variable (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
include hf hc

theorem cover {k : ℕ} (h : chain k 0 L = true) : ∃ t ∈ L, Land μ t := by
  obtain ⟨x,r,p⟩ := polar (re μ (Even.angle k)) (im μ (Even.angle k))
  have g : (⟨0,π⟩:Arc).Contains x := by
    simpa [Arc.Contains,abs_le] using And.intro r.1.le r.2
  obtain ⟨t,e,y⟩ := around h g
  obtain ⟨a,b⟩ := chain_entry h e
  have q : phase μ (Even.angle t.k) x := by rw [a]; exact p
  exact ⟨t,e,Arc.move q y,(Slice.initial Even.supplied b []).sound (frame _ hf hc)
    (nil _ _) (mem_ae_iff.mpr hf.1) (supported hf)⟩

theorem quoted_on {d : Leaf} {k : ℤ} {A B : Panel} {u v : ℝ}
    (l : Known μ L) (e : d.issue library.read L k A B = true)
    (a : Quote μ A u) (b : Quote (fold μ) B v) : (k:ℝ) ≤ u+v := by
  let Γ : Context := L.flatMap (fun x ↦ [x.atom,x.belt])
  have c : Assumptions μ (fold μ) Γ := by
    intro w hw
    obtain ⟨t,ht,htw⟩ := List.mem_flatMap.mp hw
    simp at htw
    rcases htw with rfl|rfl
    · exact (l t ht).1
    exact (l t ht).2
  refine quoted hf hc c ?_ e a b
  intro t ht
  constructor <;> exact List.mem_flatMap.mpr ⟨t,ht,by simp⟩

theorem land_wide (hL : LeftMass μ) : Land μ wide := by
  have k := wide_context hf hc hL
  exact ⟨k _ (by simp [premises]),k _ (by simp [premises])⟩

end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#check @cover
#check @quoted_on
#print axioms cover
#print axioms Land.split
#print axioms quoted_on
