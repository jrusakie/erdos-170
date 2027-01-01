module

public import Ruler170.TreeSteps

/-!
# A branch calculus for the two localization tasks

The input, intermediate and target descriptions are lists. A join can
re-use a preceding derivation, but every alternative of its conclusion
has to be treated. No admissible measure is a parameter of Derives.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Branches.Trees
open Ruler170.Borel Harmonic Bernstein

inductive Derives (p : Schedule) : Context → Alternatives → Prop
  | finish {Γ goals Δ} (select : Δ ∈ goals) (known : ∀ a ∈ Δ, a ∈ Γ) :
      Derives p Γ goals
  | stop {Γ goals} (e : Inconsistent Γ) : Derives p Γ goals
  | add {Γ goals a} (justify : Step p Γ a) (next : Derives p (a::Γ) goals) :
      Derives p Γ goals
  | forget {Γ goals Δ} (known : ∀ a ∈ Δ, a ∈ Γ) (child : Derives p Δ goals) :
      Derives p Γ goals
  | fan {Γ goals t n} (A : Arc) (C : Fin n → Arc) (old : A.atom t ∈ Γ)
      (cover : ∀ x, A.Contains x → ∃ j, (C j).Fits x)
      (child : ∀ i, Derives p ((C i).atom t::Γ) goals) : Derives p Γ goals
  | project {Γ goals t n} (q : Projection Γ t) (A : Arc) (C : Fin n → Arc)
      (old : A.atom t ∈ Γ)
      (cover : ∀ x, A.Contains x → q.Allowed x → ∃ j, (C j).Fits x)
      (child : ∀ i, Derives p ((C i).atom t::Γ) goals) : Derives p Γ goals
  | join {Γ goals middle} (before : Derives p Γ middle)
      (after : ∀ Δ ∈ middle, Derives p (Δ++Γ) goals) : Derives p Γ goals

namespace Derives
variable {p : Schedule} {Γ : Context} {goals : Alternatives}

theorem projection {t : ℝ} {n : ℕ} (q : Projection Γ t) (A : Arc) (C : Fin n → Arc)
    (old : A.atom t ∈ Γ) (pos : 0 < q.scale) {l h : ℤ} (e : q.Intersections A C l h)
    (child : ∀ i, Derives p ((C i).atom t::Γ) goals) : Derives p Γ goals :=
  .project q A C old (fun _ m g ↦ q.cover pos e m g) child

theorem sound {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (m : Frame p μ ν)
    (X : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (Y : ∀ᵐ y ∂ν, y ∈ Icc (0:ℝ) 1)
    (h : Derives p Γ goals) (H : Assumptions μ ν Γ) : Outcome μ ν goals := by
  induction h with
  | finish select known => exact ⟨_,select,fun a ha ↦ H a (known a ha)⟩
  | stop e => exact (e.false_of m H).elim
  | add j _ ih => exact ih ((cons μ ν).mpr ⟨j.sound m H X Y,H⟩)
  | forget known _ ih => exact ih (fun a ha ↦ H a (known a ha))
  | fan A C old cover _ ih =>
    obtain ⟨x,hx,p⟩ := H _ old
    obtain ⟨i,u⟩ := cover x p
    exact ih i ((cons μ ν).mpr ⟨Arc.move hx u,H⟩)
  | project q A C old cover _ ih =>
    obtain ⟨x,hx,p⟩ := H _ old
    obtain ⟨i,u⟩ := cover x p (q.allowed H hx)
    exact ih i ((cons μ ν).mpr ⟨Arc.move hx u,H⟩)
  | join _ _ first second =>
    obtain ⟨Δ,j,v⟩ := first H
    exact second Δ j ((append μ ν).mpr ⟨v,H⟩)

end Derives
end Ruler170.Branches.Trees
#print axioms Ruler170.Branches.Trees.Derives.sound
