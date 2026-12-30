module

public import SparseRulers.Basic
public import Mathlib.Data.Real.Sqrt
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Tactic

@[expose] public section

/-! # Difference bases with an ordinary height and auxiliary finite labels -/

namespace SparseRulers

/-- The finite exceptional list bounds the targets for which coverage is not required. -/
structure Cylinder (G : Type*) [AddCommGroup G] where
  length : ℕ
  pos : 0 < length
  marks : Finset (ℤ × G)
  exceptions : Finset (ℕ × G)
  bounds : ∀ x ∈ marks, 0 ≤ x.1 ∧ x.1 < length
  covers : ∀ (d : ℕ), d < length → ∀ g : G, (d,g) ∉ exceptions →
    ∃ x ∈ marks, ∃ y ∈ marks, x-y = ((d : ℤ),g)

namespace Cylinder

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

noncomputable def mass [Fintype G] (C : Cylinder G) : ℝ :=
  C.marks.card / Real.sqrt (C.length * (Fintype.card G : ℝ))

noncomputable def loss [Fintype G] (C : Cylinder G) : ℝ :=
  C.exceptions.card / (C.length * (Fintype.card G : ℝ))

/-- Change the presentation of the finite group while retaining the ordinary height. -/
noncomputable def relabel (e : G ≃+ H) (C : Cylinder G) : Cylinder H where
  length := C.length
  pos := C.pos
  marks := C.marks.map ((Function.Embedding.refl ℤ).prodMap e.toEquiv.toEmbedding)
  exceptions := C.exceptions.map ((Function.Embedding.refl ℕ).prodMap e.toEquiv.toEmbedding)
  bounds := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
    exact C.bounds u hu
  covers := by
    intro d hd g hg
    have old : (d,e.symm g) ∉ C.exceptions := by
      intro hx
      apply hg
      exact Finset.mem_map.mpr ⟨_,hx,Prod.ext rfl (e.apply_symm_apply g)⟩
    obtain ⟨x,hx,y,hy,h⟩ := C.covers d hd _ old
    refine ⟨(x.1,e x.2), Finset.mem_map.mpr ⟨x,hx,rfl⟩,
      (y.1,e y.2), Finset.mem_map.mpr ⟨y,hy,rfl⟩, Prod.ext ?_ ?_⟩
    · exact congrArg (fun z : ℤ × G ↦ z.1) h
    · change e x.2 - e y.2 = g
      rw [← map_sub, show x.2-y.2 = e.symm g from congrArg Prod.snd h, e.apply_symm_apply]

@[simp] theorem relabel_length (e : G ≃+ H) (C : Cylinder G) :
    (C.relabel e).length = C.length := rfl

@[simp] theorem relabel_mass [Fintype G] [Fintype H] (e : G ≃+ H) (C : Cylinder G) :
    (C.relabel e).mass = C.mass := by simp [mass, relabel, Fintype.card_congr e.toEquiv]

@[simp] theorem relabel_loss [Fintype G] [Fintype H] (e : G ≃+ H) (C : Cylinder G) :
    (C.relabel e).loss = C.loss := by simp [loss, relabel, Fintype.card_congr e.toEquiv]

end Cylinder
end SparseRulers
