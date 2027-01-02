module

public import Ruler170.TreeObjectives

/-!
# A verified linear step

Cells of the two residuals may differ. The two trace conditions, including
the target at every jump, follow from the admitted shapes of rows.
A nonnegative combination with pointwise domination needs no rounding.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Branches.Trees
open Ruler170.Borel Harmonic Bernstein

structure Rows (p : Schedule) (Γ : Context) where
  n : ℕ
  F : Fin n → Test
  G : Fin n → Test
  b : Fin n → ℝ
  w : Fin n → ℝ
  haveRow : ∀ i, Source p Γ (F i) (G i) (b i)
  pos : ∀ i, 0 ≤ w i

namespace Rows
variable {p : Schedule} {Γ : Context} (a : Rows p Γ)

def rhs := ∑ i, a.w i * a.b i
def diff₁ (f : Test) (x : ℝ) := f.val x - ∑ i, a.w i * (a.F i).val x
def diff₂ (g : Test) (x : ℝ) := g.val x - ∑ i, a.w i * (a.G i).val x

def Positive (f g : Test) (b : ℝ) : Prop :=
  b ≤ a.rhs ∧ (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ a.diff₁ f x) ∧ (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ a.diff₂ g x)

def Checked (f g : Test) (b : ℝ) : Prop :=
  ∃ (l r : ℝ) (O P : Set ℝ), l ≤ 0 ∧ r ≤ 0 ∧
    b ≤ a.rhs + √2.43677664*l + 0.43677664*r ∧
    Objective f ∧ Objective g ∧
    (∀ i, Fact.row (a.F i) (a.G i) (a.b i) ∈ Γ → Prior (a.F i) (a.G i)) ∧
    (Ioo (0:ℝ) 1 \ O).Finite ∧ (Ioo (0:ℝ) 1 \ P).Finite ∧
    Covered O (a.diff₁ f) l ∧ Covered P (a.diff₂ g) r

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f g : Test} {b : ℝ}
  (m : Frame p μ ν) (H : Assumptions μ ν Γ)
  (X : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (Y : ∀ᵐ y ∂ν, y ∈ Icc (0:ℝ) 1)
include m H X Y

theorem positive (u : a.Positive f g b) : b ≤ action μ f + action ν g := by
  obtain ⟨le,P,Q⟩ := u
  have L := integrate (f := f) (F := a.F) (w := a.w) X m.mass.1 le_rfl P
  have R := integrate (f := g) (F := a.G) (w := a.w) Y m.mass.2.1 le_rfl Q
  have S := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    mul_le_mul_of_nonneg_left ((a.haveRow i).sound m H) (a.pos i)
  unfold rhs at le
  simp only [mul_add,Finset.sum_add_distrib] at S
  linarith only [L,R,S,le]

theorem checked (u : a.Checked f g b) : b ≤ action μ f + action ν g := by
  obtain ⟨l,r,O,P,hl,hr,q,U,V,old,J,K,L,R⟩ := u
  have E (i) := (a.haveRow i).stable (fun h ↦ (old i h).stable)
  have A : Trace O f a.F := trace J U.direct.above (fun i ↦ (E i).1)
  have B : Trace P g a.G := trace K V.direct.above (fun i ↦ (E i).2)
  exact q.trans (Branches.dual X Y m.mass.1 m.mass.2.1
    (fun i ↦ (a.haveRow i).sound m H) a.pos A B hl hr L.lower R.lower)

end Rows

inductive Linear (p : Schedule) (Γ : Context) : Test → Test → ℝ → Prop
  | source {f g b c} (s : Source p Γ f g b) (bound : c ≤ b) : Linear p Γ f g c
  | combine {f g b} (a : Rows p Γ) (u : a.Positive f g b) : Linear p Γ f g b
  | checked {f g b} (a : Rows p Γ) (u : a.Checked f g b) : Linear p Γ f g b

theorem Linear.sound {p : Schedule} {Γ : Context} {f g : Test} {b : ℝ}
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (m : Frame p μ ν)
    (H : Assumptions μ ν Γ)
    (X : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (Y : ∀ᵐ y ∂ν, y ∈ Icc (0:ℝ) 1)
    (u : Linear p Γ f g b) : b ≤ action μ f + action ν g := by
  cases u with
  | source s le => exact le.trans (s.sound m H)
  | combine a v => exact a.positive m H X Y v
  | checked a v => exact a.checked m H X Y v

end Ruler170.Branches.Trees
#print axioms Ruler170.Branches.Trees.Linear.sound
