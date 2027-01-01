module

public import Ruler170.TreeFacts

/-!
# Cutting arcs without choosing a global argument

A cut has finitely many children. For a projection we prove that the
integer translations which can meet the parent are exactly the ones
that have to be considered. A cut with no children proves exclusion.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Branches.Trees
open Ruler170.Borel Harmonic Bernstein

structure Arc where
  center : ℝ
  radius : ℝ

namespace Arc

def lo (A : Arc) := A.center - A.radius
def hi (A : Arc) := A.center + A.radius

def Contains (A : Arc) (x : ℝ) : Prop := |x-A.center| ≤ A.radius

def Fits (A : Arc) (x : ℝ) : Prop := ∃ k : ℤ, A.Contains (x-k*(2*π))

def atom (A : Arc) (t : ℝ) := Fact.arc t A.center A.radius

theorem iff {A : Arc} {x : ℝ} : A.Contains x ↔ x ∈ Icc A.lo A.hi := by
  rw [Contains,abs_le,mem_Icc,lo,hi]
  constructor <;> intro H <;> constructor <;> linarith only [H]

theorem fits {A : Arc} {x : ℝ} (h : A.Contains x) : A.Fits x :=
  ⟨0,by simpa using h⟩

theorem move {x t : ℝ} {μ : Measure ℝ} (p : phase μ t x)
    {A : Arc} (m : A.Fits x) : sector μ t A.center A.radius := by
  obtain ⟨k,h⟩ := m
  refine ⟨x-k*(2*π),?_,h⟩
  unfold phase Polar at p ⊢
  rw [cos_sub_int_mul_two_pi,sin_sub_int_mul_two_pi]
  exact p

end Arc

structure Projection (Γ : Context) (t : ℝ) where
  X : ℝ
  Y : ℝ
  z : ℝ
  θ : ℝ
  R : ℝ
  l : ℝ
  h : ℝ
  bound : down (vector t X Y) z ∈ Γ
  band : Fact.band t l h ∈ Γ
  cosEq : X = R*cos θ
  sinEq : Y = R*sin θ
  pos : 0 < R

namespace Projection
variable {Γ : Context} {t : ℝ} (q : Projection Γ t)

def scale := q.R * √(if 0 < q.z then q.h else q.l)
def Allowed (x : ℝ) := q.z ≤ q.scale * cos (x-q.θ)

theorem allowed {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : Assumptions μ ν Γ) {x : ℝ} (p : phase μ t x) : q.Allowed x := by
  have B := (down_iff μ ν _ _).mp (H _ q.bound)
  rw [vector_eval] at B
  exact project_bound p (H _ q.band) B q.cosEq q.sinEq q.pos

def width := arccos (q.z/q.scale)

/-- Test translates only between the two computed integer endpoints. -/
def Intersections (A : Arc) {n : ℕ} (C : Fin n → Arc) (l h : ℤ) : Prop :=
  (l:ℝ) ≤ (A.lo-q.θ-q.width)/(2*π) ∧ (A.hi-q.θ+q.width)/(2*π) ≤ (h:ℝ) ∧
  ∀ k ∈ Icc l h, ∀ x ∈ Icc A.lo A.hi,
    |x-(q.θ+k*(2*π))| ≤ q.width → ∃ i, (C i).Fits x

theorem cover {A : Arc} {n : ℕ} {C : Fin n → Arc} {l h : ℤ}
    (pos : 0 < q.scale) (e : q.Intersections A C l h) {x : ℝ}
    (m : A.Contains x) (g : q.Allowed x) : ∃ i, (C i).Fits x := by
  have c : q.z/q.scale ≤ cos (x-q.θ) :=
    (div_le_iff₀ pos).mpr ((show q.z ≤ _ from g).trans_eq (mul_comm _ _))
  obtain ⟨k,K⟩ := (project_arc c).2
  have P : 0 < 2*π := by positivity
  have I := Arc.iff.mp m
  have E := abs_le.mp K
  change -q.width ≤ x-(q.θ+k*(2*π)) ∧ x-(q.θ+k*(2*π)) ≤ q.width at E
  have L : (l:ℝ) ≤ k := e.1.trans ((div_le_iff₀ P).mpr (by linarith only [I.1,E]))
  have R : (k:ℝ) ≤ h :=
    le_trans ((le_div_iff₀ P).mpr (by linarith only [I.2,E])) e.2.1
  exact e.2.2 k ⟨by exact_mod_cast L,by exact_mod_cast R⟩ x I K

theorem impossible (p : q.scale < q.z) (x : ℝ) : ¬q.Allowed x := by
  have h : 0 ≤ q.scale := mul_nonneg q.pos.le (sqrt_nonneg _)
  have H := mul_le_mul_of_nonneg_left (cos_le_one (x-q.θ)) h
  rw [mul_one] at H
  exact not_le_of_gt (H.trans_lt p)

end Projection
end Ruler170.Branches.Trees
#print axioms Ruler170.Branches.Trees.Projection.cover
