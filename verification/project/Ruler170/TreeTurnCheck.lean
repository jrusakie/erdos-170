module

public import Ruler170.TreeTurnColumn

/-!
# A kernel check for all three arrays of a leaf
-/

@[expose] public section
namespace Ruler170.Branches.Trees.Turn
open Ruler170.Borel Harmonic CosInt Ruler170.Branches.Trees.Even

namespace Word

variable {α : Type}

def collect (f : α → Word) (xs : List α) : Word :=
  xs.foldr (fun a z ↦ (f a).add z) (const 0)

theorem rep_collect {f : α → Word} {g : α → ℕ → ℤ} {xs : List α}
    (h : ∀ a ∈ xs, (f a).Rep (g a)) :
    (collect f xs).Rep (fun j ↦ (xs.map (fun x ↦ g x j)).sum) := by
  induction xs with
  | nil => simpa only [collect,List.foldr_nil,List.map_nil,List.sum_nil] using rep_const 0
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h a List.mem_cons_self).add (ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb)))

theorem rep_initial (k : ℕ) (u : ℤ) :
    (scale u (below k)).Rep (fun j ↦ if j < k then u else 0) := by
  simpa only [mul_ite,mul_one,mul_zero] using (rep_below k).scale u

theorem rep_final (k : ℕ) (u : ℤ) :
    ((const u).sub (scale u (below k))).Rep (fun j ↦ if j < k then 0 else u) := by
  simpa only [sub_ite,sub_self,sub_zero] using (rep_const u).sub (rep_initial k u)

end Word

def Gate.code (p : ℕ) (e : Gate) : Word :=
  (Word.scale e.u (.below (5*e.k+p))).add
    ((Word.const e.v).sub (.scale e.v (.below (200-5*e.k+p))))

def windowCode (G : List Gate) (p : ℕ) : Word :=
  (Word.scale den (.below (20+p))).sub (.collect (Gate.code p) G)

theorem windowCode_rep (G : List Gate) (p : ℕ) : (windowCode G p).Rep (traceValue G p) := by
  apply (Word.rep_initial (20+p) den).sub
  apply Word.rep_collect (g := fun e : Gate ↦ e.offset p)
  intro e _
  exact (Word.rep_initial _ _).add (Word.rep_final _ _)

def Mode.primaryCode (T : ℕ → Column) (m : Mode) : Word :=
  (Word.scale m.x (block (T m.s.k).x)).add (.scale m.y (block (T m.s.k).y))

def Mode.secondaryCode (T : ℕ → Column) (m : Mode) : Word :=
  Word.scale m.c (block (T m.s.k).z)

def Leaf.frontCode (L : Leaf) (T : ℕ → Column) (p : ℕ) : Word :=
  ((Word.scale S (windowCode L.gates p)).sub (.const L.floor₁)).sub
    (.collect (Mode.primaryCode T) L.modes)

def Leaf.backCode (L : Leaf) (T : ℕ → Column) : Word :=
  (Word.const (-L.floor₂)).sub (.collect (Mode.secondaryCode T) L.modes)

def Leaf.test (L : Leaf) (T : ℕ → Column) (P : List Slice) : Bool :=
  L.paid P && (L.frontCode T 0).accept && (L.frontCode T 1).accept && (L.backCode T).accept

variable {T : ℕ → Column} {P : List Slice} {L : Leaf}
    (a : ready T) (u : L.paid P = true)

include u in
theorem Leaf.tones (m : Mode) (hm : m ∈ L.modes) : m.s.k ≤ 40 := by
  have t := List.all_eq_true.mp (active u) m hm
  simp only [Mode.check,Mode.allowed,Bool.and_eq_true,decide_eq_true_eq] at t
  exact t.1.1.1.2.1

include a
include u in
theorem Leaf.front_rep (p : ℕ) : (L.frontCode T p).Rep (L.front p) := by
  apply (((windowCode_rep L.gates p).scale S).sub (Word.rep_const L.floor₁)).sub
  apply Word.rep_collect (g := Mode.one)
  intro m hm
  have t := tones u m hm
  exact ((a.cosine t).scale m.x).add ((a.sine t).scale m.y)

include u in
theorem Leaf.back_rep : (L.backCode T).Rep L.back := by
  apply (Word.rep_const (-L.floor₂)).sub
  apply Word.rep_collect (g := Mode.two)
  intro m hm
  exact (a.score (tones u m hm)).scale m.c

theorem Leaf.checked (h : L.test T P = true) : L.paid P = true ∧ L.Grid := by
  simp only [test,Bool.and_eq_true] at h
  obtain ⟨⟨⟨paid,l⟩,r⟩,s⟩ := h
  exact ⟨paid,(front_rep a paid 0).nonneg l,(front_rep a paid 1).nonneg r,
      (back_rep a paid).nonneg s⟩

def Proved (P : List Slice) : Prop :=
  ∀ Γ : Context, (∀ s ∈ P, s.atom ∈ Γ ∧ s.belt ∈ Γ) → Derives chart Γ [[leftHalf]]

theorem Leaf.proved (h : L.test T P = true) : Proved P := by
  obtain ⟨paid,gs⟩ := Leaf.checked a h
  exact fun _ known ↦ Leaf.derive paid gs supplied known

end Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Turn
#check @Leaf.proved
#print axioms Leaf.checked
#print axioms Leaf.proved
