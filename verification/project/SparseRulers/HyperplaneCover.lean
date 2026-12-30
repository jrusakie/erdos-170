module

public import SparseRulers.Pencil
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-! # A single system of subspaces for a family of edge-disjoint matchings -/

namespace SparseRulers

/-- Each row enumerates a matching; an edge determines its row. -/
structure Matchings (D I B Y : Type*) where
  left : D → I ↪ B
  right : D → I ↪ Y
  unique_row : ∀ {d e i j}, left d i = left e j → right d i = right e j → d = e

namespace Matchings

variable {D I B Y : Type*} (M : Matchings D I B Y)

noncomputable def partner (d : D) (y : Y) : Option I := by
  classical
  exact if h : ∃ i, M.right d i = y then some h.choose else none

theorem partner_eq_some {d : D} {y : Y} {i : I} :
    M.partner d y = some i ↔ M.right d i = y := by
  classical
  unfold partner
  split
  next h =>
    simp only [Option.some.injEq]
    exact ⟨fun he ↦ he ▸ h.choose_spec,
      fun he ↦ (M.right d).injective (h.choose_spec.trans he.symm)⟩
  next h =>
    simp only [reduceCtorEq, false_iff]
    exact fun he ↦ h ⟨i, he⟩

@[simp] theorem partner_right (d : D) (i : I) : M.partner d (M.right d i) = some i :=
  M.partner_eq_some.mpr rfl

end Matchings

namespace Pencil

private theorem extend_embedding {I B E : Type*} [Fintype I] [Fintype B] [Fintype E]
    (j : I ↪ B) (l : I ↪ E) (h : Fintype.card B ≤ Fintype.card E) :
    ∃ s : B ↪ E, ∀ i, s (j i) = l i := by
  classical
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le h
  let a := j.trans g
  let e := a.toEquivRange.symm.trans l.toEquivRange
  refine ⟨g.trans e.extendSubtype.toEmbedding, fun i ↦ ?_⟩
  change e.extendSubtype (a i) = l i
  rw [e.extendSubtype_apply_of_mem _ ⟨i, rfl⟩]
  simp [e]

section Plane
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

def horizontal (θ : E) : Option F → E
  | none => 1
  | some t => algebraMap F E t + θ

def vertical : Option F → E
  | none => 0
  | some _ => 1

private theorem horizontal_ne {θ : E} (hθ : ∀ t : F, algebraMap F E t + θ ≠ 0)
    (i : Option F) : horizontal θ i ≠ 0 := by
  cases i <;> simp [horizontal, hθ]

noncomputable def slopes (θ : E) (hθ : ∀ t : F, algebraMap F E t + θ ≠ 0) :
    Option F ↪ E where
  toFun i := vertical i / horizontal θ i
  inj' := by
    intro i j
    cases i <;> cases j <;> simp [vertical, horizontal, hθ]
    exact (hθ _).symm

private theorem kills_direction (θ : E) (f : Module.Dual F (E × E)) :
    ∃ i : Option F, f (horizontal θ i, vertical i) = 0 := by
  by_cases h : f (1, 0) = 0
  · exact ⟨none, h⟩
  · let t := -f (θ, 1) / f (1, 0)
    refine ⟨some t, ?_⟩
    have he : (horizontal θ (some t), vertical (some t)) = t • ((1 : E), (0 : E)) + (θ, 1) := by
      ext <;> simp [horizontal, vertical, Algebra.smul_def]
    rw [he, map_add, map_smul, smul_eq_mul]
    dsimp [t]
    field_simp
    ring

private theorem normalized_dual {w : E} (hw : w ≠ 0) : ∃ f : Module.Dual F E, f w = 1 := by
  have h : ¬∀ f : Module.Dual F E, f w = 0 :=
    fun h ↦ hw ((Module.forall_dual_apply_eq_zero_iff F w).mp h)
  push_neg at h
  obtain ⟨f, hf⟩ := h
  exact ⟨(f w)⁻¹ • f, by simp [hf]⟩

end Plane

section Assembly
variable {F E B D Y : Type*} [Field F] [Field E] [Algebra F E]
variable [Fintype B] [DecidableEq B]

abbrev Family (E B D : Type*) := D → Block E B

def componentwise {X : Type*} [AddCommGroup X] [Module F X]
    (g : D → X →ₗ[F] X) : (D → X) →ₗ[F] (D → X) :=
  LinearMap.pi fun d ↦ (g d).comp (LinearMap.proj d)

noncomputable def heavyMap (s : D → Option B ↪ E) (b : B) :
    Family E B D →ₗ[F] Family E B D × Family E B D :=
  LinearMap.id.prod (componentwise fun d ↦ s d (some b) • LinearMap.id)

noncomputable def rowMap (M : Matchings D (Option F) B Y) (s : D → Option B ↪ E)
    (w : Option F → E) (f : Option F → Module.Dual F E) (y : Y) (d : D) :
    Block E B →ₗ[F] Block E B :=
  match M.partner d y with
  | none => s d none • LinearMap.id
  | some i => blockMap (fun b ↦ s d (some b)) (M.left d i) (w i) (f i)

noncomputable def rowTip (M : Matchings D (Option F) B Y) (w : Option F → E)
    (y : Y) (d : D) : Block E B :=
  match M.partner d y with
  | none => diagonal 1
  | some i => tip (M.left d i) (w i)

noncomputable def lightMap (M : Matchings D (Option F) B Y) (s : D → Option B ↪ E)
    (w : Option F → E) (f : Option F → Module.Dual F E) (y : Y) :
    (Family E B D × F) →ₗ[F] Family E B D × Family E B D :=
  (LinearMap.fst F _ _).prod ((componentwise (rowMap M s w f y)).coprod
    (LinearMap.id.smulRight (rowTip M w y)))

private theorem light_injective [Nonempty D] (M : Matchings D (Option F) B Y)
    (s : D → Option B ↪ E) (w : Option F → E) (hw : ∀ i, w i ≠ 0)
    (f : Option F → Module.Dual F E) (y : Y) : Function.Injective (lightMap M s w f y) := by
  have htip : rowTip M w y ≠ 0 := by
    intro he
    let d : D := Classical.choice ‹Nonempty D›
    have hd : rowTip M w y d = 0 := congrFun he d
    unfold rowTip at hd
    split at hd
    · exact one_ne_zero (congrArg Prod.fst hd)
    next i _ =>
      have hz := congrArg (fun z : Block E B ↦ z.2 (M.left d i)) hd
      exact hw i (by simpa [tip] using hz)
  rintro ⟨x, c⟩ ⟨x', c'⟩ he
  have hx : x = x' := congrArg Prod.fst he
  subst x'
  have he' := congrArg Prod.snd he
  change componentwise _ x + c • rowTip M w y = componentwise _ x + c' • rowTip M w y at he'
  exact Prod.ext rfl ((smul_left_injective F htip) (add_left_cancel he'))

private theorem scalar_eq_zero {X : Type*} [AddCommGroup X] [Module E X]
    {a b : E} {x : X} (hab : a ≠ b) (h : a • x = b • x) : x = 0 := by
  have hz : (a-b) • x = 0 := by rw [sub_smul, h, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hab)

omit [Fintype B] [DecidableEq B] in
private theorem heavy_inf (s : D → Option B ↪ E) {b b' : B} (hbb : b ≠ b') :
    LinearMap.range (heavyMap (F := F) s b) ⊓ LinearMap.range (heavyMap (F := F) s b') = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨⟨x, rfl⟩, ⟨z, hz⟩⟩
  have he : z = x := congrArg Prod.fst hz
  subst z
  have hx : x = 0 := by
    funext d
    apply scalar_eq_zero ((s d).injective.ne (Option.some_injective _ |>.ne hbb.symm))
    exact congrArg (fun v : Family E B D × Family E B D ↦ v.2 d) hz
  simp [hx]

def diagonalMap : E →ₗ[F] Block E B :=
  LinearMap.id.prod (LinearMap.pi fun _ ↦ LinearMap.id)

noncomputable def slot [DecidableEq D] (d : D) :
    (E × E) →ₗ[F] Family E B D × Family E B D :=
  let insert := (LinearMap.single F (fun _ : D ↦ Block E B) d).comp diagonalMap
  insert.prodMap insert

private theorem common_line [DecidableEq D] (M : Matchings D (Option F) B Y)
    (s : D → Option B ↪ E) (w z : Option F → E) (f : Option F → Module.Dual F E)
    (hf : ∀ i, f i (w i) = 1) (hs : ∀ d i, s d (some (M.left d i)) * w i = z i)
    (d : D) (i : Option F) {v : Family E B D × Family E B D}
    (h : v ∈ LinearMap.range (heavyMap (F := F) s (M.left d i)) ⊓
      LinearMap.range (lightMap M s w f (M.right d i))) :
    ∃ t : F, v = t • slot (F := F) d (w i, z i) := by
  obtain ⟨⟨x, rfl⟩, ⟨⟨x', c⟩, hl⟩⟩ := h
  have hx' : x' = x := congrArg Prod.fst hl
  subst x'
  have row (e : D) : rowMap M s w f (M.right d i) e (x e) +
      c • rowTip M w (M.right d i) e = s e (some (M.left d i)) • x e :=
    congrArg (fun v : Family E B D × Family E B D ↦ v.2 e) hl
  have chosen := row d
  simp only [rowMap, rowTip, M.partner_right] at chosen
  have inj (e : D) : Function.Injective (fun b : B ↦ s e (some b)) :=
    (s e).injective.comp (Option.some_injective _)
  obtain ⟨rfl, t, ht⟩ := at_chosen (inj d) (hf i) chosen
  have zero_else (e : D) (hed : e ≠ d) : x e = 0 := by
    have he := row e
    simp only [zero_smul, add_zero, rowMap] at he
    cases hmate : M.partner e (M.right d i) with
    | none =>
      rw [hmate] at he
      exact scalar_eq_zero ((s e).injective.ne (by simp)) he
    | some j =>
      rw [hmate] at he
      apply at_other (inj e) _ he
      intro hleft
      exact hed (M.unique_row hleft.symm (M.partner_eq_some.mp hmate))
  refine ⟨t, Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ ?_)⟩
  · change x e = t • Pi.single (M := fun _ : D ↦ Block E B) d (diagonal (w i)) e
    by_cases he : e = d
    · subst e
      rw [Pi.single_eq_same]
      exact ht
    · simp [he, zero_else e he]
  · change s e (some (M.left d i)) • x e =
      t • Pi.single (M := fun _ : D ↦ Block E B) d (diagonal (z i)) e
    by_cases he : e = d
    · subst e
      rw [Pi.single_eq_same, ht, smul_comm, ← hs d i]
      rfl
    · simp [he, zero_else e he]

end Assembly

end Pencil

/-- The coordinates are explicit cyclic factors when the ground field is a prime field. -/
structure HyperplaneCover {D I B Y : Type*} (F : Type*) [Field F] (M : Matchings D I B Y) where
  halfDim : ℕ
  pos : 0 < halfDim
  heavy : B → Submodule F (Fin (halfDim + halfDim) → F)
  light : Y → Submodule F (Fin (halfDim + halfDim) → F)
  heavy_dim : ∀ b, Module.finrank F (heavy b) = halfDim
  light_dim : ∀ y, Module.finrank F (light y) + 1 = halfDim
  complementary : ∀ b b', b ≠ b' → heavy b ⊔ heavy b' = ⊤
  covers : ∀ d v, ∃ i, v ∈ heavy (M.left d i) ⊔ light (M.right d i)

namespace Pencil

open Module

private theorem assemble {F E B D Y : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] [FiniteDimensional F E] [Fintype B] [Fintype D] [Nonempty D]
    (M : Matchings D (Option F) B Y) (hB : Fintype.card (Option B) ≤ Fintype.card E)
    (hF : Fintype.card F < Fintype.card E) : Nonempty (HyperplaneCover F M) := by
  classical
  obtain ⟨θ, hθ⟩ : ∃ θ : E, ∀ t : F, algebraMap F E t + θ ≠ 0 := by
    by_contra! h
    have hs : Function.Surjective (algebraMap F E) := by
      intro x
      obtain ⟨t, ht⟩ := h (-x)
      exact ⟨t, by linear_combination ht⟩
    exact (not_le_of_gt hF) (Fintype.card_le_of_surjective _ hs)
  choose s hs using fun d ↦ extend_embedding ((M.left d).trans Function.Embedding.some)
    (slopes θ hθ) hB
  let w := horizontal (F := F) θ
  have hw : ∀ i, w i ≠ 0 := horizontal_ne hθ
  choose f hf using fun i ↦ normalized_dual (F := F) (hw i)
  have hline (d : D) (i : Option F) : s d (some (M.left d i)) * w i = vertical i := by
    rw [show s d (some (M.left d i)) = vertical i / w i from hs d i]
    exact div_mul_cancel₀ _ (hw i)
  let X := Family E B D
  let m := finrank F X
  let P (b : B) := (LinearMap.range (heavyMap (F := F) s b)).dualAnnihilator
  let R (y : Y) := (LinearMap.range (lightMap M s w f y)).dualAnnihilator
  let e : Dual F (X × X) ≃ₗ[F] (Fin (m + m) → F) := LinearEquiv.ofFinrankEq _ _ (by
    rw [Subspace.dual_finrank_eq, Module.finrank_prod, Module.finrank_pi]
    simp [m])
  refine ⟨⟨m, Module.finrank_pos, fun b ↦ (P b).map e.toLinearMap,
    fun y ↦ (R y).map e.toLinearMap, ?_, ?_, ?_, ?_⟩⟩
  · intro b
    rw [e.finrank_map_eq]
    have hr := Subspace.finrank_add_finrank_dualAnnihilator_eq
      (LinearMap.range (heavyMap (F := F) s b))
    have hinj : Function.Injective (heavyMap (F := F) s b) := fun _ _ h ↦ congrArg Prod.fst h
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod] at hr
    change finrank F (P b) = finrank F X
    change finrank F X + finrank F (P b) = finrank F X + finrank F X at hr
    omega
  · intro y
    rw [e.finrank_map_eq]
    have hr := Subspace.finrank_add_finrank_dualAnnihilator_eq
      (LinearMap.range (lightMap M s w f y))
    rw [LinearMap.finrank_range_of_inj (light_injective M s w hw f y),
      Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at hr
    change finrank F X + 1 + finrank F (R y) = finrank F X + finrank F X at hr
    change finrank F (R y) + 1 = finrank F X
    omega
  · intro b b' h
    rw [← Submodule.map_sup, ← Subspace.dualAnnihilator_inf_eq, heavy_inf s h,
      Submodule.dualAnnihilator_bot, Submodule.map_top, LinearEquiv.range]
  · intro d v
    let φ := e.symm v
    obtain ⟨i, hi⟩ := kills_direction θ (φ.comp (slot (B := B) d))
    refine ⟨i, ?_⟩
    rw [← Submodule.map_sup, Submodule.mem_map_equiv, ← Subspace.dualAnnihilator_inf_eq]
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro u hu
    obtain ⟨t, rfl⟩ := common_line M s w vertical f hf hline d i hu
    change φ (t • slot (F := F) d (w i, vertical i)) = 0
    rw [map_smul, show φ (slot (F := F) d (w i, vertical i)) = 0 from hi, smul_zero]

end Pencil

/-- Simultaneous covers for arbitrary edge-disjoint matchings of size `q + 1`.
The single ambient vector space works for every target row. -/
theorem Matchings.nonempty_hyperplaneCover {D B Y : Type*} [Fintype B] [Fintype D] [Nonempty D]
    (q : ℕ) [hq : Fact q.Prime] (M : Matchings D (Option (ZMod q)) B Y) :
    Nonempty (HyperplaneCover (ZMod q) M) := by
  classical
  let k := Fintype.card B + q + 2
  let E := GaloisField q k
  letI : Fintype E := Fintype.ofFinite E
  have hc : Fintype.card E = q^k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card q k (by dsimp [k]; omega)
  have hlarge : k < q^k := Nat.lt_pow_self hq.out.one_lt
  apply Pencil.assemble (E := E) M
  · rw [hc, Fintype.card_option]
    dsimp [k] at *
    omega
  · rw [hc, ZMod.card]
    dsimp [k] at *
    omega

end SparseRulers
