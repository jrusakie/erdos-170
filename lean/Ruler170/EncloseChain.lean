module

public import Ruler170.EncloseChart

/-!
# A checked partition including the two ends of the interval
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

def knot : ℕ := 160197160517235491630022977709940886996095991

def chain : ℕ → List Panel → Bool
  | i,[] => decide (i = B)
  | i,u::us => decide (u.l = i) && u.valid && chain u.r us

theorem knot_eq : edge knot = b₀ := by norm_num [edge,knot,B,b₀]

namespace Chain
variable {i : ℕ} {us : List Panel} {u : Panel}

theorem cons (h : chain i (u::us) = true) :
    u.l = i ∧ u.valid = true ∧ chain u.r us = true := by
  simpa only [chain,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h

theorem bounded (h : chain i us = true) : i ≤ B := by
  induction us generalizing i with
  | nil => exact (of_decide_eq_true h : i = B).le
  | cons u us ih =>
    obtain ⟨rfl,a,b⟩ := cons h
    exact (valid u a).le.trans (ih b)

theorem inside (h : chain i us = true) (m : u ∈ us) :
    i ≤ u.l ∧ u.valid = true ∧ u.r ≤ B := by
  induction us generalizing i with
  | nil => simp at m
  | cons v us ih =>
    obtain ⟨rfl,a,b⟩ := cons h
    rcases List.mem_cons.mp m with rfl|e
    · exact ⟨le_rfl,a,bounded b⟩
    obtain ⟨l,x,y⟩ := ih b e
    exact ⟨(valid v a).le.trans l,x,y⟩

theorem sizes (h : chain i us = true) : us.all Panel.valid = true :=
  List.all_eq_true.mpr (fun _ m ↦ (inside h m).2.1)

theorem covers {x : ℝ} (h : chain i us = true) (e : i < B) (a : x ∈ Icc (edge i) 1) :
    ∃ u ∈ us, x ∈ domain u := by
  induction us generalizing i with
  | nil => exact (e.ne (of_decide_eq_true h)).elim
  | cons u us ih =>
    obtain ⟨rfl,v,b⟩ := cons h
    rcases (bounded b).eq_or_lt with q|q
    · refine ⟨u,List.mem_cons_self,?_⟩
      rw [domain,ite_eq_left q,hull,q,edge_end]
      exact a
    rcases lt_or_ge x (edge u.r) with r|r
    · refine ⟨u,List.mem_cons_self,?_⟩
      rw [domain,ite_eq_right q.ne]
      exact ⟨a.1,r⟩
    obtain ⟨y,f,g⟩ := ih b q ⟨r,a.2⟩
    exact ⟨y,List.mem_cons_of_mem u f,g⟩

end Chain

end Ruler170.Enclose
#print axioms Ruler170.Enclose.Chain.covers
