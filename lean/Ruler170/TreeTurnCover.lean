module

public import Ruler170.TreeTurnCheck

/-!
# Branching with circular covers

The last endpoint 6284/1000 lies above a full turn. A child adds the
new band and phase to the previous context. The same proof may serve
several parent sectors contained in a larger interval.
-/

@[expose] public section
open Real Set
namespace Ruler170.Branches.Trees.Turn
open Ruler170.Borel Harmonic Ruler170.Branches.Trees.Even

def chain (k a : ℕ) : List Slice → Bool
  | [] => decide (6284 ≤ a)
  | s::L => decide (s.k = k ∧ s.l ≤ a ∧ s.valid = true) && chain k s.h L

variable {k a : ℕ} {L P : List Slice}

theorem chain_entry (c : chain k a L = true) {s : Slice} (e : s ∈ L) :
    s.k = k ∧ s.valid = true := by
  induction L generalizing a with
  | nil => simp at e
  | cons t L ih =>
    rw [chain,Bool.and_eq_true,decide_eq_true_eq] at c
    rcases List.mem_cons.mp e with rfl|e
    · exact ⟨c.1.1,c.1.2.2⟩
    exact ih c.2 e

noncomputable section

theorem on_segment (c : chain k a L = true) {x : ℝ}
    (l : (a:ℝ)/1000 ≤ x) (h : x < 6284/1000) :
    ∃ s ∈ L, s.arc.Contains x := by
  induction L generalizing a with
  | nil =>
    have u : (6284:ℝ) ≤ a := by
      exact_mod_cast (show 6284 ≤ a from of_decide_eq_true c)
    linarith only [u,l,h]
  | cons t L ih =>
    rw [chain,Bool.and_eq_true,decide_eq_true_eq] at c
    rcases le_or_gt x ((t.h:ℝ)/1000) with u|u
    · have lo : (t.l:ℝ) ≤ a := by exact_mod_cast c.1.2.1
      have v : t.l ≤ t.h := (of_decide_eq_true c.1.2.2).2.1
      exact ⟨t,List.mem_cons_self,(Slice.contains v).mpr ⟨by linarith only [lo,l],u⟩⟩
    obtain ⟨s,e,b⟩ := ih c.2 u.le
    exact ⟨s,List.mem_cons_of_mem _ e,b⟩

theorem around (c : chain k 0 L = true) {x : ℝ} (m : (⟨0,π⟩:Arc).Contains x) :
    ∃ s ∈ L, s.arc.Fits x := by
  have b : -π ≤ x ∧ x ≤ π := by simpa [Arc.Contains,abs_le] using m
  have e : ∃ z : ℤ, 0 ≤ x-z*(2*π) ∧ x-z*(2*π) < 6284/1000 := by
    rcases le_or_gt 0 x with h|h
    · refine ⟨0,by simpa using h,?_⟩
      norm_num
      linarith only [pi_lt_d6,b.2]
    refine ⟨-1,?_,?_⟩ <;> norm_num <;> linarith only [h,pi_lt_d6,pi_pos,b.1]
  obtain ⟨z,l,h⟩ := e
  obtain ⟨s,t,r⟩ := on_segment c (by simpa using l) h
  exact ⟨s,t,z,r⟩

def Children (P L : List Slice) : Prop := ∀ s ∈ L, Proved (s::P)

theorem Children.nil : Children P [] := by simp [Children]

theorem Children.cons {s : Slice} (a : Proved (s::P)) (b : Children P L) :
    Children P (s::L) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|h
  · exact a
  exact b _ h

theorem branch (c : chain k 0 L = true) (done : Children P L) : Proved P := by
  intro Γ known
  apply Derives.add (.circle (angle k))
  apply Derives.fan (t := angle k) ⟨0,π⟩ (fun j : Fin L.length ↦ (L.get j).arc)
    List.mem_cons_self
  · intro x hx
    obtain ⟨s,hs,r⟩ := around c hx
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hs
    exact ⟨j,r⟩
  intro j
  have e := L.get_mem j
  obtain ⟨eq,v⟩ := chain_entry c e
  apply Derives.add (Slice.initial supplied v _)
  apply done (L.get j) e
  intro s hs
  rcases List.mem_cons.mp hs with rfl|h
  · constructor
    · apply List.mem_cons_of_mem
      rw [Slice.atom,eq]
      exact List.mem_cons_self
    exact List.mem_cons_self
  obtain ⟨u,w⟩ := known s h
  exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ u)),
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ w))⟩

theorem root {i : Fin 10} {s : Slice} (eq : s.k = 9) (valid : s.valid = true)
    (bounds : ∀ x, (RootArc.cuts i).Contains x → (s.l:ℝ)/1000 ≤ x ∧ x ≤ (s.h:ℝ)/1000)
    (done : Proved [s]) : RootArc.Solved i := by
  have v : s.l ≤ s.h := (of_decide_eq_true valid).2.1
  have e : angle s.k = RootArc.tone := by rw [eq]; norm_num [angle,RootArc.tone]
  apply RootArc.solved_of_derives (p := chart)
  have st : Step chart [(RootArc.cuts i).atom RootArc.tone] s.atom := by
    rw [Slice.atom,e]
    apply Step.shift (RootArc.cuts i) s.arc List.mem_cons_self
    intro x h
    exact ⟨0,by simpa using (Slice.contains v).mpr (bounds x h)⟩
  apply Derives.add st
  apply Derives.add (Slice.initial supplied valid _)
  apply done
  intro t ht
  rw [List.mem_singleton.mp ht]
  exact ⟨List.mem_cons_of_mem _ List.mem_cons_self,List.mem_cons_self⟩

end
end Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Turn
#check @branch
#check @root
#print axioms around
#print axioms branch
#print axioms root
