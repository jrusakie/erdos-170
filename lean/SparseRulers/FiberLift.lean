module

public import SparseRulers.Cylinder
public import SparseRulers.HyperplaneCover
public import Mathlib.FieldTheory.Finiteness

@[expose] public section

/-! # Realizing each good height and tag in both parity classes -/

namespace SparseRulers

abbrev LiftTags (G : Type*) (q t : ℕ) := G × ZMod 2 × (Fin t → ZMod q)

section
variable {B Y G : Type*} [Fintype B] [Fintype Y] [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {n q : ℕ} [Fact q.Prime] {good : Finset (Fin n × G)}

private theorem card_subspace {V : Type*} [AddCommGroup V] [Module (ZMod q) V] [Fintype V]
    (S : Submodule (ZMod q) V) [Fintype S] :
    Fintype.card S = q ^ Module.finrank (ZMod q) S := by
  rw [Module.card_eq_pow_finrank (K := ZMod q), ZMod.card]

theorem lift_matchings (hn : 0 < n) (base : B → ℤ × G) (partner : Y → ℤ × G)
    (hb : ∀ b, 0 ≤ (base b).1 ∧ (base b).1 < n)
    (hy : ∀ y, 0 ≤ (partner y).1 ∧ (partner y).1 < n)
    (M : Matchings good (Option (ZMod q)) B Y) (H : HyperplaneCover (ZMod q) M)
    (even : ∀ d : good, ∃ b c, b ≠ c ∧ base b - base c = ((d.val.1.val : ℤ),d.val.2))
    (odd : ∀ (d : good) i, base (M.left d i) - partner (M.right d i) =
      ((d.val.1.val : ℤ),d.val.2) ∨ partner (M.right d i) - base (M.left d i) =
      ((d.val.1.val : ℤ),d.val.2)) :
    ∃ C : Cylinder (LiftTags G q (H.halfDim+H.halfDim)), C.length = n ∧
      C.marks.card ≤ Fintype.card B*q^H.halfDim + Fintype.card Y*q^(H.halfDim-1) ∧
      C.exceptions.card ≤ (Finset.univ \ good).card*(2*q^(H.halfDim+H.halfDim)) := by
  classical
  let V := Fin (H.halfDim+H.halfDim) → ZMod q
  let put (z : ℤ × G) (e : ZMod 2) (v : V) : ℤ × LiftTags G q (H.halfDim+H.halfDim) :=
    (z.1,z.2,e,v)
  let heavy := Finset.univ.biUnion (fun b : B ↦
    (Finset.univ : Finset (H.heavy b)).image fun v : H.heavy b ↦ put (base b) 0 v.val)
  let light := Finset.univ.biUnion (fun y : Y ↦
    (Finset.univ : Finset (H.light y)).image fun v : H.light y ↦ put (partner y) 1 v.val)
  let marks := heavy ∪ light
  have hin (b : B) (v : V) (hv : v ∈ H.heavy b) : put (base b) 0 v ∈ marks := by
    apply Finset.mem_union_left
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨⟨v,hv⟩,Finset.mem_univ _,rfl⟩⟩
  have lin (y : Y) (v : V) (hv : v ∈ H.light y) : put (partner y) 1 v ∈ marks := by
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨⟨v,hv⟩,Finset.mem_univ _,rfl⟩⟩
  let omitted := (Finset.univ \ good) ×ˢ (Finset.univ : Finset (ZMod 2 × V))
  let bad := omitted.image fun x ↦ (x.1.1.val,x.1.2,x.2)
  refine ⟨{ length := n, pos := hn, marks := marks, exceptions := bad,
            bounds := ?_, covers := ?_ }, rfl, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨b, _, h⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h
      exact hb b
    · obtain ⟨y, _, h⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h
      exact hy y
  · rintro j hj ⟨a,e,v⟩ hbad
    have hgood : ((⟨j,hj⟩ : Fin n),a) ∈ good := by
      by_contra h
      exact hbad (Finset.mem_image.mpr ⟨((⟨j,hj⟩,a), e,v), by simp [omitted, h], rfl⟩)
    let d : good := ⟨(⟨j,hj⟩,a),hgood⟩
    have parity : e=0 ∨ e=1 := by fin_cases e <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases parity with rfl | rfl
    · obtain ⟨b,c,hbc,h⟩ := even d
      have hv : v ∈ H.heavy b ⊔ H.heavy c := by rw [H.complementary _ _ hbc]; trivial
      obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp hv
      refine ⟨_,hin b x hx,_,hin c (-y) ((H.heavy c).neg_mem hy),?_⟩
      exact Prod.ext (congrArg (fun z : ℤ × G ↦ z.1) h) (Prod.ext (congrArg Prod.snd h)
        (Prod.ext (sub_self _) (by simpa [put] using hxy)))
    · obtain ⟨i,hi⟩ := H.covers d v
      obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp hi
      rcases odd d i with h | h
      · refine ⟨_, hin _ x hx, _, lin _ (-y) ((H.light _).neg_mem hy), ?_⟩
        exact Prod.ext (congrArg (fun z : ℤ × G ↦ z.1) h) (Prod.ext (congrArg Prod.snd h)
          (Prod.ext (rfl : (0 : ZMod 2)-1=1) (by simpa [put] using hxy)))
      · refine ⟨_, lin _ y hy, _, hin _ (-x) ((H.heavy _).neg_mem hx), ?_⟩
        exact Prod.ext (congrArg (fun z : ℤ × G ↦ z.1) h) (Prod.ext (congrArg Prod.snd h)
          (Prod.ext (sub_zero _) (by simpa [put, add_comm] using hxy)))
  · apply (Finset.card_union_le heavy light).trans (Nat.add_le_add ?_ ?_)
    · apply (Finset.card_biUnion_le).trans
      calc
        _ ≤ ∑ _b : B, q^H.halfDim := Finset.sum_le_sum fun b _ ↦
          Finset.card_image_le.trans (by rw [Finset.card_univ, card_subspace, H.heavy_dim])
        _ = _ := by simp
    · apply (Finset.card_biUnion_le).trans
      calc
        _ ≤ ∑ _y : Y, q^(H.halfDim-1) := Finset.sum_le_sum fun y _ ↦
          Finset.card_image_le.trans (by
            rw [Finset.card_univ, card_subspace, show Module.finrank (ZMod q) (H.light y) =
              H.halfDim-1 by have := H.light_dim y; omega])
        _ = _ := by simp
  · apply Finset.card_image_le.trans
    simp [omitted, V, Fintype.card_prod, ZMod.card]

end
end SparseRulers
