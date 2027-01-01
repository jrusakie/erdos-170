module

public import Projection

@[expose] public section

/-! # A shared vertex space for all the ordinary difference matchings -/

namespace SparseRulers.Projection

open Module

variable {K B D : Type*} [Field K] [DecidableEq B] [DecidableEq D]

/-- One private coordinate per vertex beside the common plane in each row. -/
abbrev RowBlock (K B : Type*) := K × K × (B → K)

/-- Two private rows ensure that the target of the projection has dimension at least three. -/
abbrev Ambient (K B D : Type*) := (D ⊕ Bool) → RowBlock K B

def direction : Option K ⊕ B → RowBlock K B
  | .inl none => (0, 1, 0)
  | .inl (some a) => (1, a, 0)
  | .inr b => (0, 0, Pi.single b 1)

private theorem direction_ne (s : Option K ⊕ B) : direction s ≠ 0 := by
  rcases s with (_ | a) | b
  · exact fun h ↦ one_ne_zero (congrArg (fun z : RowBlock K B ↦ z.2.1) h)
  · exact fun h ↦ one_ne_zero (congrArg Prod.fst h)
  · intro he
    simpa [direction] using congrArg (fun z : RowBlock K B ↦ z.2.2 b) he

private theorem disjoint_directions {s t : Option K ⊕ B} (hne : s ≠ t) :
    Disjoint (K ∙ direction s) (K ∙ direction t) := by
  rw [Submodule.disjoint_span_singleton' (direction_ne t), Submodule.mem_span_singleton]
  rintro ⟨a, ha⟩
  have h₁ := congrArg Prod.fst ha
  have h₂ := congrArg (fun z : RowBlock K B ↦ z.2.1) ha
  have hb (b : B) := congrArg (fun z : RowBlock K B ↦ z.2.2 b) ha
  rcases s with (_ | s) | s <;> rcases t with (_ | t) | t <;>
    simp_all [direction, Pi.single_apply, smul_eq_mul]
  simpa [Pi.single_eq_of_ne (Ne.symm hne)] using congrFun ha t

noncomputable def slot {I : Type*} (e : Bool × I ↪ B) (b : B) : I ⊕ B := by
  classical
  exact if h : b ∈ Set.range e then .inl h.choose.2 else .inr b

omit [DecidableEq B] in
private theorem slot_apply {I : Type*} (e : Bool × I ↪ B) (x : Bool × I) :
    slot e (e x) = .inl x.2 := by
  classical
  have hx : e x ∈ Set.range e := ⟨x, rfl⟩
  simp [slot, hx]

omit [DecidableEq B] in
private theorem eq_or_endpoints {I : Type*} (e : Bool × I ↪ B) {b c : B}
    (he : slot e b = slot e c) : b = c ∨ ∃ i, (b = e (false, i) ∧ c = e (true, i)) ∨
      (b = e (true, i) ∧ c = e (false, i)) := by
  classical
  by_cases hb : b ∈ Set.range e
  · obtain ⟨⟨u, i⟩, rfl⟩ := hb
    by_cases hc : c ∈ Set.range e
    · obtain ⟨⟨v, j⟩, rfl⟩ := hc
      simp only [slot_apply, Sum.inl.injEq] at he
      subst j
      cases u <;> cases v <;> simp
    · simp [slot, hc] at he
  · by_cases hc : c ∈ Set.range e <;> simp_all [slot]

variable (edges : D → Bool × Option K ↪ B)

noncomputable def slotAt (b : B) : D ⊕ Bool → Option K ⊕ B
  | .inl d => slot (edges d) b
  | .inr _ => .inr b

noncomputable def vertexSpace (b : B) : Subspace K (Ambient K B D) :=
  Submodule.pi Set.univ fun j ↦ K ∙ direction (slotAt edges b j)

omit [DecidableEq D] in
theorem vertexSpace_dim [Fintype D] (b : B) :
    finrank K (vertexSpace edges b) = Fintype.card D + 2 := by
  let P (j : D ⊕ Bool) := K ∙ direction (slotAt edges b j)
  let e : vertexSpace edges b ≃ₗ[K] (∀ j, P j) :=
    { toFun := fun x j ↦ ⟨x.val j, Submodule.mem_pi.mp x.property j (Set.mem_univ j)⟩
      invFun := fun x ↦ ⟨fun j ↦ (x j).val, Submodule.mem_pi.mpr fun j _ ↦ (x j).property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hd j : finrank K (P j) = 1 := finrank_span_singleton (direction_ne _)
  have (j : D ⊕ Bool) : FiniteDimensional K (P j) := by dsimp [P]; infer_instance
  have (j : D ⊕ Bool) : Module.Free K (P j) := Module.Free.of_divisionRing ..
  let line (j : D ⊕ Bool) : P j ≃ₗ[K] K := LinearEquiv.ofFinrankEq _ _ (by simp [hd])
  rw [(e.trans (LinearEquiv.piCongrRight line)).finrank_eq, Module.finrank_pi, Fintype.card_sum]
  rfl

variable {edges}

def edgeVector (d : D) (i : Option K) : Ambient K B D :=
  Pi.single (.inl d) (direction (.inl i))

theorem edgeVector_ne (d : D) (i : Option K) : edgeVector (B := B) d i ≠ 0 := by
  intro he
  exact direction_ne (B := B) (.inl i) (by simpa [edgeVector] using congrFun he (.inl d))

/-- A positive ordinary distance is determined by the unordered endpoints of the edge.
This prevents the two vertices from sharing a second line. -/
theorem vertex_inf {B J : Finset ℕ} (edges : (d : J) → Bool × Option K ↪ B)
    (lengths : ∀ d i, ((edges d (true, i)).val : ℕ) = (edges d (false, i)).val + d.val)
    (d : J) (i : Option K) :
    vertexSpace edges (edges d (false, i)) ⊓ vertexSpace edges (edges d (true, i)) =
      K ∙ edgeVector (B := B) d i := by
  let b := edges d (false, i)
  let c := edges d (true, i)
  have hbc : b ≠ c := fun h ↦ Bool.false_ne_true (congrArg Prod.fst ((edges d).injective h))
  have away (j : J ⊕ Bool) (hj : j ≠ .inl d) :
      slotAt edges b j ≠ slotAt edges c j := by
    cases j with
    | inr k => simpa [slotAt] using hbc
    | inl e =>
      intro h
      rcases eq_or_endpoints (edges e) h with heq | ⟨k, ⟨hb, hc⟩ | ⟨hb, hc⟩⟩
      · exact hbc heq
      all_goals
        have hd : c.val = b.val + d.val := lengths d i
        have hh := lengths e k
        rw [← hb, ← hc] at hh
        apply hj
        congr 1
        exact Subtype.ext (by omega)
  rw [vertexSpace, vertexSpace, shared_row (.inl d) _ _ (fun j hj ↦ disjoint_directions (away j hj))]
  simp only [b, c, slotAt, slot_apply, inf_idem, Submodule.map_span, Set.image_singleton]
  rfl

/-- Every functional kills at least one of the assigned directions even when its restriction
to the plane is zero. -/
theorem kills_edge (f : Module.Dual K (Ambient K B D)) (d : D) :
    ∃ i : Option K, f (edgeVector d i) = 0 := by
  let x := edgeVector (B := B) d (some (0 : K))
  let y := edgeVector (B := B) d (none : Option K)
  by_cases hy : f y = 0
  · exact ⟨none, hy⟩
  let a := -f x / f y
  refine ⟨some a, ?_⟩
  have he : edgeVector (B := B) d (some a) = x + a • y := by
    funext j
    by_cases hj : j = Sum.inl d
    · subst j
      simp [x, y, edgeVector, direction]
    · simp [x, y, edgeVector, Pi.single_eq_of_ne hj]
  rw [he, map_add, map_smul, smul_eq_mul]
  dsimp [a]
  field_simp
  ring

end SparseRulers.Projection
