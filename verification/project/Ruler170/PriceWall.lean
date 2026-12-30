module

public import Ruler170.GapNumeric

/-! Cotas independientes en intervalos cerrados para una misma sucesión de polinomios. -/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets.Ranges
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section

structure Wall where
  lo : ℕ
  hi : ℕ
  top : ℕ
deriving DecidableEq

def tick (t : ℕ) := t * 10^43

def Wall.limit (w : Wall) : ℤ := w.top * 10^178 - 10^170

def Wall.verify (a p : Pulse) (w : Wall) : Bool :=
  decide (p.1 ≤ tick w.lo) || decide (tick w.hi < a.1) ||
    check a.2 (p.1-a.1) w.limit

def cell (g : List Wall) (a p : Pulse) : Bool :=
  decide (a.1 ≤ p.1) && decide (p.1 ≤ stop) && decide (a.2.length ≤ 60) &&
    g.all (Wall.verify a p)

def scan (g : List Wall) : Pulse → Train → Pulse → Bool
  | a,[],d => a == d
  | a,p::u,d => cell g a p && scan g (Caps.step a p) u d

variable {g : List Wall} {a p b d : Pulse} {x : ℝ} {u v : Train}

theorem concat (h : scan g a u b = true) (q : scan g b v d = true) :
    scan g a (u++v) d = true := by
  induction u generalizing a with
  | nil =>
    rw [scan,beq_iff_eq] at h
    rwa [h,List.nil_append]
  | cons p u ih =>
    rw [scan,Bool.and_eq_true] at h
    rw [List.cons_append,scan,Bool.and_eq_true]
    exact ⟨h.1,ih h.2⟩

theorem cell_ok (h : cell g a p = true) :
    a.1 ≤ p.1 ∧ p.1 ≤ stop ∧ a.2.length ≤ 60 ∧
      ∀ w ∈ g, Wall.verify a p w = true := by
  simp only [cell,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem before (h : scan g a u d = true) (e : x < edge a.1) : read u x = 0 := by
  induction u generalizing a with
  | nil => rfl
  | cons p u ih =>
    rw [scan,Bool.and_eq_true] at h
    have H := e.trans_le (edge_le.mpr (cell_ok h.1).1)
    rw [read_cons,atom,ite_eq_right H.not_ge,ih h.2 H,zero_add]

theorem inside (h : cell g a p = true) {w : Wall} (m : w ∈ g)
    (e : x ∈ Icc (edge (tick w.lo)) (edge (tick w.hi)))
    (l : edge a.1 ≤ x) (r : x < edge p.1) :
    |E a.2 (x-edge a.1)| ≤ (w.limit:ℝ)+1e60 := by
  obtain ⟨t,n,k,hc⟩ := cell_ok h
  have I : edge (p.1-a.1) ≤ 2 := by
    rw [← end_value,edge_le]
    exact (Nat.sub_le _ _).trans n
  have Y : x-edge a.1 ∈ Icc (0:ℝ) (edge (p.1-a.1)) := by
    rw [edge_sub t]
    exact ⟨sub_nonneg.mpr l,by linarith only [r]⟩
  have j := hc w m
  simp only [Wall.verify,Bool.or_eq_true,decide_eq_true_eq] at j
  have Q : check a.2 (p.1-a.1) w.limit = true := by
    rcases j with (b|b)|b
    · exact (r.not_ge ((edge_le.mpr b).trans e.1)).elim
    · exact (b.not_ge (edge_le.mp (l.trans e.2))).elim
    exact b
  exact (check_ok I Q Y).trans (add_le_add le_rfl
    ((pow_le_pow_left₀ (by norm_num) (by norm_num : (4:ℝ) ≤ 8) _).trans (Caps.finite _ k)))

end
end Ruler170.Jets.Ranges
open Ruler170.Jets.Ranges
#check @concat
#check @inside
#print axioms concat
#print axioms inside
