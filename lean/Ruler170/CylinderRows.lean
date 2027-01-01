module

public import Ruler170.CutMeasure
public import Mathlib.Data.Nat.ModEq

/-!
# Projecting a cylinder onto its rows

The adjacent-lag condition is that of jgabel27 and Codex,
Left to Solve PR 275340, revision b53502fada92950b4d4c569b907864366d2627b4.
The projection below only needs one lag at a time.
-/

@[expose] public section
open MeasureTheory Measure Finset
open scoped ENNReal NNReal
noncomputable section
namespace Ruler170.Cylinder
open SparseRulers Histogram Ruler170.Bands Ruler170.Dual

abbrev Board := Finset (ℕ × ℕ)

def CylinderTest (h w : ℕ) (B : Board) :=
  (∀ p ∈ B, p.1 ≤ h ∧ p.2 < w) ∧
  ∀ d : ℕ, d < h → ∀ r : ℕ, r < w → ∃ u < w, ∃ v < w, u = (v + r) % w ∧
    ∀ t ∈ ({d,d+1} : Finset ℕ), ∃ a ≤ h, ∃ b ≤ h, (a,u) ∈ B ∧ (b,v) ∈ B ∧ a = b + t

def row {B : Board} (x : B) : ℕ := x.val.1

def Counts {ι : Type*} [Fintype ι] (h w : ℕ) (site : ι → ℕ) :=
  (∀ i, site i ≤ h) ∧ ∀ d : ℕ, d ≤ h → w ≤ Histogram.multiplicity site d

variable {h w : ℕ} {B : Board}

theorem pairs (b : CylinderTest h w B) (a : 0 < h) {t : ℕ} (e : t ≤ h) (r : Fin w) :
    ∃ p : B × B, (row p.1:ℤ) - row p.2 = t ∧
      p.1.val.2 = (p.2.val.2 + r.val) % w := by
  obtain ⟨d,l,H⟩ : ∃ d : ℕ, d < h ∧ t ∈ ({d,d+1} : Finset ℕ) := by
    refine ⟨t-1,by omega,?_⟩
    simp only [mem_insert,mem_singleton]
    omega
  obtain ⟨u,_,v,_,x,g⟩ := b.2 d l _ r.isLt
  obtain ⟨m,_,n,_,M,N,y⟩ := g t H
  refine ⟨(⟨(m,u),M⟩,⟨(n,v),N⟩),?_,x⟩
  change (m:ℤ) - n = t
  omega

theorem projected (b : CylinderTest h w B) (a : 0 < h) : Counts h w (@row B) := by
  classical
  refine ⟨fun i ↦ (b.1 _ i.property).1,fun t e ↦ ?_⟩
  choose p d r using pairs b a e
  have I : Function.Injective p := by
    intro x y g
    have H := r x
    rw [g,r y] at H
    have R : y.val ≡ x.val [MOD w] := Nat.ModEq.add_left_cancel' _ H
    unfold Nat.ModEq at R
    rw [Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] at R
    exact Fin.ext R.symm
  have S : univ.image p ⊆ univ.filter (fun z : B × B ↦ (row z.1:ℤ)-row z.2 = t) := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,d x⟩
  have E := card_le_card S
  rw [card_image_of_injective _ I,card_univ,Fintype.card_fin] at E
  exact E

end Ruler170.Cylinder
#print axioms Ruler170.Cylinder.projected
