module

public import SparseRulers.Fold
public import SparseRulers.FiberLift
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-! # Removing all the auxiliary coordinates -/

namespace SparseRulers.Cylinder

def ReducibleTags (G : Type*) [AddCommGroup G] [Fintype G] : Prop :=
  ∀ (C : Cylinder G) (ε : ℝ), 0 < ε → ∃ S : Cylinder (ZMod 1), C.length ≤ S.length ∧
    S.mass ≤ C.mass+ε ∧ S.loss ≤ C.loss+2/(C.length : ℝ)+ε

private theorem change_group {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] (e : G ≃+ H) (h : ReducibleTags H) : ReducibleTags G := by
  intro C ε hε
  simpa only [relabel_length, relabel_mass, relabel_loss] using h (C.relabel e) ε hε

private theorem add_coordinate {G : Type*} [AddCommGroup G] [Fintype G] {h : ℕ} [NeZero h]
    (ih : ReducibleTags G) : ReducibleTags (G × ZMod h) := by
  classical
  intro C ε hε
  obtain ⟨T,hL,hM,hE⟩ := fold C (ε/2) (by positivity)
  obtain ⟨S,hL',hM',hE'⟩ := ih T (ε/2) (by positivity)
  have hold : (0 : ℝ) < C.length := by exact_mod_cast C.pos
  have hnew : (0 : ℝ) < T.length := by exact_mod_cast T.pos
  have hu : 2/(T.length : ℝ) ≤ 1/C.length := by
    rw [div_le_div_iff₀ hnew hold,one_mul]
    exact_mod_cast hL
  refine ⟨S, by omega, by linarith, ?_⟩
  linarith only [hE,hE',hu,show 2/(C.length : ℝ) = 1/C.length+1/C.length by ring]

private theorem trivial_group {G : Type*} [AddCommGroup G] [Fintype G] [Unique G] :
    ReducibleTags G := by
  intro C ε hε
  let S := C.relabel (AddEquiv.ofUnique : G ≃+ ZMod 1)
  refine ⟨S,le_rfl,?_,?_⟩
  · simp [S,hε.le]
  · simp only [S,relabel_loss]
    have : 0 ≤ 2/(C.length : ℝ) := by positivity
    linarith

def splitVector (q n : ℕ) :
    (Fin (n+1) → ZMod q) ≃+ ((Fin n → ZMod q) × ZMod q) where
  toEquiv := (Fin.consEquiv (fun _ : Fin (n+1) ↦ ZMod q)).symm.trans (Equiv.prodComm ..)
  map_add' _ _ := rfl

private theorem vector (q : ℕ) [NeZero q] (n : ℕ) : ReducibleTags (Fin n → ZMod q) := by
  induction n with
  | zero => exact trivial_group
  | succ n ih => exact change_group (splitVector q n) (add_coordinate ih)

/-- Fold the coordinates of any finite vector tag, including a dual space presented in a
basis. The boundary term depends only on the initial length. -/
theorem reduce_vector {G : Type*} [AddCommGroup G] [Fintype G] {q t : ℕ} [NeZero q]
    (e : G ≃+ (Fin t → ZMod q)) (C : Cylinder G) (ε : ℝ) (hε : 0 < ε) :
    ∃ S : Cylinder (ZMod 1), C.length ≤ S.length ∧ S.mass ≤ C.mass + ε ∧
      S.loss ≤ C.loss + 2 / (C.length : ℝ) + ε :=
  change_group e (vector q t) C ε hε

/-- The total terminal loss is bounded independently of the dimension of the vector tag. -/
theorem reduce_tags (p q t : ℕ) [NeZero p] [NeZero q] (C : Cylinder (LiftTags (ZMod p) q t))
    (ε : ℝ) (hε : 0 < ε) : ∃ S : Cylinder (ZMod 1), C.length ≤ S.length ∧
      S.mass ≤ C.mass+ε ∧ S.loss ≤ C.loss+2/(C.length : ℝ)+ε := by
  have h : ReducibleTags (ZMod 2 × (Fin t → ZMod q)) :=
    change_group AddEquiv.prodComm (add_coordinate (vector q t))
  exact change_group AddEquiv.prodComm (add_coordinate h) C ε hε

end SparseRulers.Cylinder
