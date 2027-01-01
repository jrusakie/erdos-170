module

public import Ruler170.BinColumns
public import Ruler170.BranchRows

/-!
# From finite Bernstein segment certificates to the dual bound

The input for each segment is a representation on the open cells, the
two lattice checks and a finite tree of integer coefficient comparisons.
-/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Bernstein

structure Segment where
  bin : Fin 125
  l : ℕ
  r : ℕ
  start : l < r
  stop : r ≤ 32
  terms : ℕ
  kind : Fin terms → Kind
  a : Fin terms → ℝ
  T : ℝ
  w : Fin terms → ℤ
  c : Fin terms → Data
  b : ℤ

namespace Segment
variable (s : Segment)

def Here (z : ℝ) :=
  ∃ x ∈ Icc (0:ℝ) 1, z = point s.bin x ∧ 32*x ∈ Icc (s.l:ℝ) s.r

def costOf := cost s.b s.terms s.T

structure Checked (O : Set ℝ) (R : ℝ → ℝ) : Prop where
  use : ∀ z ∈ O, s.Here z → R z = ∑ j, s.a j * (s.kind j).read z
  pos : 0 < s.T
  weights : ∀ j, |U*s.a j/s.T-s.w j| ≤ 1
  norm : ∑ j, |s.w j| ≤ U
  lattice : ∀ j i, i ≤ 19 → |(s.kind j).coeff s.bin i-s.c j i| ≤ 1
  proof : Proof 19 s.b (combine s.w s.c) s.l s.r

variable {s} {O : Set ℝ} {R : ℝ → ℝ}

theorem Checked.pay (h : s.Checked O R) {z : ℝ} (t : z ∈ O) (u : s.Here z) :
    s.costOf ≤ R z := by
  rw [h.use z t u]
  obtain ⟨x,g,rfl,d⟩ := u
  have P : point s.bin x ∈ Icc (0:ℝ) 1 := by
    have H : (s.bin.val:ℝ) ≤ 124 := by
      exact_mod_cast (show s.bin.val ≤ 124 by have := s.bin.isLt; omega)
    unfold point
    exact ⟨by have := g.1; positivity,by linarith only [H,g.2]⟩
  have E (j : Fin s.terms) := approximation g ((s.kind j).error s.bin g) (h.lattice j)
  have D : (s.l:ℝ) < s.r := by exact_mod_cast s.start
  simpa only [costOf,Fintype.card_fin] using bound h.pos h.weights h.norm
    (fun j ↦ (s.kind j).absolute P) E g D d h.proof

end Segment

def Covered (O : Set ℝ) (R : ℝ → ℝ) (m : ℝ) : Prop :=
  (m = 0 ∧ ∀ z ∈ O, R z = 0) ∨
    ∃ (n : ℕ) (s : Fin n → Segment),
      (∀ j, (s j).Checked O R ∧ m ≤ (s j).costOf) ∧ ∀ z ∈ O, ∃ j, (s j).Here z

theorem Covered.lower {O : Set ℝ} {R : ℝ → ℝ} {m : ℝ} (h : Covered O R m) :
    ∀ z ∈ O, m ≤ R z := by
  intro z hz
  rcases h with ⟨rfl,k⟩|⟨n,s,c,e⟩
  · exact (k z hz).symm.le
  obtain ⟨j,p⟩ := e z hz
  exact (c j).2.trans ((c j).1.pay hz p)

end Ruler170.Bernstein

namespace Ruler170.Branches
open Ruler170.Borel Bernstein

theorem Frame.bernstein {ι : Type} [Fintype ι] {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {p : Schedule} {j k : ℕ}
    {f g : Test} {F G : ι → Test} {b w : ι → ℝ} {O P : Set ℝ} {l r : ℝ}
    (m : Frame p μ ν) (X : Quadrature.Small j μ) (Y : Quadrature.Small k ν)
    (a : ∀ i, b i ≤ action μ (F i) + action ν (G i)) (q : ∀ i, 0 ≤ w i)
    (t : Trace O f F) (s : Trace P g G) (l₀ : l ≤ 0) (r₀ : r ≤ 0)
    (L : Covered O (fun x ↦ f.val x - ∑ i, w i*(F i).val x) l)
    (R : Covered P (fun y ↦ g.val y - ∑ i, w i*(G i).val y) r) :
    (∑ i, w i*b i) + √2.43677664*l + 0.43677664*r ≤ action μ f + action ν g :=
  m.dual X Y a q t s l₀ r₀ L.lower R.lower

end Ruler170.Branches
#print axioms Ruler170.Branches.Frame.bernstein
