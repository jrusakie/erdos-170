module

public import Ruler170.ShiftLines

/-! Acumulación del error del traslado para todas las bandas a la vez. -/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets.Ranges
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section

namespace Spline
open Ruler170.Affine.Spill

def gate (g : List Zone) (a p : Pulse) :=
  decide (a.1 ≤ p.1) && decide (p.1 ≤ stop) && decide (a.2.length ≤ 60) &&
    g.all (active a p)

def run (g : List Zone) : Pulse → Train → Pulse → Bool
  | a,[],d => a == d
  | a,p::s,d => gate g a p && run g (Caps.step a p) s d

variable {g : List Zone} {a p b d : Pulse} {x : ℝ} {s v : Train}

theorem append (h : run g a s b = true) (q : run g b v d = true) :
    run g a (s++v) d = true := by
  induction s generalizing a with
  | nil =>
    rw [run,beq_iff_eq] at h
    rwa [h,List.nil_append]
  | cons u s ih =>
    rw [run,Bool.and_eq_true] at h
    rw [List.cons_append,run,Bool.and_eq_true]
    exact ⟨h.1,ih h.2⟩

theorem gate_ok (h : gate g a p = true) :
    a.1 ≤ p.1 ∧ p.1 ≤ stop ∧ a.2.length ≤ 60 ∧
      ∀ w ∈ g, active a p w = true := by
  simp only [gate,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem zero_before (h : run g a s d = true) (e : x < edge a.1) : read s x = 0 := by
  induction s generalizing a with
  | nil => rfl
  | cons u s ih =>
    rw [run,Bool.and_eq_true] at h
    have H := e.trans_le (edge_le.mpr (gate_ok h.1).1)
    rw [read_cons,atom,ite_eq_right H.not_ge,ih h.2 H,zero_add]

theorem enclose (h : run g a s d = true) {w : Zone} (m : w ∈ g) (c : 5 ≤ w.lo)
    (e : localTest w x) (l : edge a.1 ≤ x) (r : x < edge d.1) (f : x ≤ 2) :
    -(10^90 * line w.lower x) + 10^74 - s.length * 1e60 ≤ E a.2 (x-edge a.1) + read s x ∧
    E a.2 (x-edge a.1) + read s x ≤ 10^90 * line w.upper x - 10^74 + s.length * 1e60 := by
  induction s generalizing a with
  | nil =>
    rw [run,beq_iff_eq] at h
    subst a
    exact (r.not_ge l).elim
  | cons u s ih =>
    rw [run,Bool.and_eq_true] at h
    obtain ⟨i,n,k,G⟩ := gate_ok h.1
    rw [read_cons,atom,List.length_cons,Nat.cast_add,Nat.cast_one]
    by_cases q : edge u.1 ≤ x
    · rw [ite_eq_left q]
      have K := ih h.2 q
      simp only [Caps.step,E_add] at K
      have W := abs_le.mp ((advance (p := a.2) i ⟨q,f⟩).trans (Caps.finite _ k))
      constructor <;> linarith only [W.1,W.2,K.1,K.2]
    have M := lt_of_not_ge q
    rw [ite_eq_right q,zero_before h.2 M,zero_add,add_zero]
    have J := active_bound i n c (G w m) e l M
    have L : (0:ℝ) ≤ s.length := by positivity
    constructor <;> linarith only [J.1,J.2,L]

def Begins (q : Data) : Pulse := (0,q.head.tail.tail)

def Bounded (q : Data) (g : List Zone) :=
  ∀ w ∈ g, ∀ x, localTest w x → -bend q x ≤ line w.lower x ∧ bend q x ≤ line w.upper x

theorem verify_bend {q : Data} (h : run g (Begins q) q.steps d = true)
    (len : q.steps.length ≤ 1000) (endPt : tick 116 ≤ d.1)
    (ok : ∀ w ∈ g, 5 ≤ w.lo ∧ w.hi ≤ 111) : Bounded q g := by
  intro w m x e
  obtain ⟨L,R⟩ := ok w m
  have a : (0:ℝ) < x ∧ x < 1.16 := by
    have J : (5:ℝ) ≤ w.lo := by exact_mod_cast L
    have K : (w.hi:ℝ) ≤ 111 := by exact_mod_cast R
    rw [localTest,start_eq,start_eq,mem_Ioo] at e
    constructor <;> linarith only [J,K,e.1,e.2]
  have k : edge (Begins q).1 = 0 := by norm_num [Begins,edge]
  have b : x < edge d.1 := by
    rw [show (1.16:ℝ) = edge (tick 116) by norm_num [tick,edge,B]] at a
    exact a.2.trans_le (edge_le.mpr endPt)
  have f := enclose h m L e (k.trans_le a.1.le) b (a.2.le.trans (by norm_num))
  rw [k,sub_zero] at f
  have n : (q.steps.length:ℝ) ≤ 1000 := by exact_mod_cast len
  simp only [Begins] at f
  unfold bend
  constructor <;> linarith only [f.1,f.2,n]

end Spline

end
end Ruler170.Jets.Ranges
open Ruler170.Jets.Ranges
#check @Spline.append
#check @Spline.enclose
#check @Spline.verify_bend
#print axioms Spline.append
#print axioms Spline.enclose
#print axioms Spline.verify_bend
