module

public import Ruler170.JointChain

/-! Geometría y coste de los nudos que realmente cruzan el cuadrado. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


theorem node_range {n : ℕ} {us : List Panel} {u : ℕ × ℤ} {e : ℤ}
    (c : chain n us = true) (h : u ∈ nodes e us) : n ≤ u.1 ∧ u.1 ≤ B := by
  induction us generalizing n e with
  | nil =>
    have : n = B := of_decide_eq_true c
    simp only [nodes,List.mem_singleton] at h
    rw [this,h]
    exact ⟨le_rfl,le_rfl⟩
  | cons p us ih =>
    obtain ⟨rfl,v,t⟩ := Chain.cons c
    have d := (Enclose.valid _ v).le
    rw [nodes,List.mem_cons] at h
    rcases h with rfl|a
    · exact ⟨le_rfl,d.trans (Chain.bounded t)⟩
    obtain ⟨l,r⟩ := ih t a
    exact ⟨d.trans l,r⟩

theorem mesh_short {x y : ℝ} (p : x ∈ mesh) (q : y ∈ mesh) : x-y < 1 :=
  lt_of_le_of_lt (sub_le_sub p.2 q.1) short

theorem mesh_mid {a b x : ℝ} (p : a ∈ mesh) (q : b ∈ mesh) (h : x ∈ Ioc a b) :
    x ∈ mesh := ⟨p.1.trans h.1.le,h.2.trans q.2⟩

namespace Passage

def free : Passage → ℕ
  | .plus => B
  | .minus => B
  | .total => knot

def price : Passage → ℝ
  | .plus => 0.907
  | .minus => 0.907
  | .total => 2.54

variable (w : Passage) {n : ℕ} {x y : ℝ}

theorem price_pos : 0 < w.price := by cases w <;> norm_num [price]

theorem speed_abs : |w.speed| = 1 := by cases w <;> norm_num [speed]

theorem active (p : x ∈ mesh) (q : y ∈ mesh) (e : w.input x y = Enclose.edge n)
    (l : knot ≤ n) (r : n ≤ B) :
    n ≠ w.free ∧ |w.coeff x y| ≤ w.price := by
  have P := edge_le.mpr l
  have Q := edge_le.mpr r
  rw [knot_eq,← e] at P
  rw [edge_end,← e] at Q
  cases w <;> simp only [free,input,coeff,price] at e P Q ⊢
  · have s : b₀ ≤ |x-y| := P.trans (le_abs_self _)
    rw [abs_of_pos (exp_pos _)]
    refine ⟨?_,lag_weight p q s⟩
    intro E
    rw [E,edge_end] at e
    exact (mesh_short p q).ne e
  · have s : b₀ ≤ |x-y| := by rw [abs_sub_comm]; exact P.trans (le_abs_self _)
    rw [abs_of_pos (exp_pos _)]
    refine ⟨?_,lag_weight p q s⟩
    intro E
    rw [E,edge_end] at e
    exact (mesh_short q p).ne e
  rw [abs_of_pos (cosh_pos _)]
  refine ⟨?_,line_weight p q Q⟩
  intro E
  rw [E,knot_eq] at e
  exact (left_end.trans_le (add_le_add p.1 q.1)).ne e.symm

def expense (d : ℤ) (u : ℕ × ℤ) :=
  w.price * (toll w.free u : ℝ) / |(d:ℝ)|

def claim (d : ℤ) (u : ℕ × ℤ) (y : ℝ) :=
  (u.2:ℝ)*w.speed*w.coeff (w.mark u.1 y) y / (d:ℝ)

theorem expense_nonneg (d : ℤ) (u : ℕ × ℤ) : 0 ≤ w.expense d u := by
  have N : 0 ≤ toll w.free u := by unfold toll; split <;> simp
  exact div_nonneg (mul_nonneg w.price_pos.le (by exact_mod_cast N)) (abs_nonneg _)

theorem claim_bound (d : ℤ) {u : ℕ × ℤ} (q : y ∈ mesh) (e : w.mark u.1 y ∈ mesh)
    (l : knot ≤ u.1) (r : u.1 ≤ B) :
    |w.claim d u y| ≤ w.expense d u := by
  obtain ⟨m,s⟩ := w.active e q (w.input_mark _ _) l r
  rw [claim,expense,toll,ite_eq_right m,abs_div,abs_mul,abs_mul,speed_abs,
    mul_one,Int.cast_abs,mul_comm w.price]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left s (abs_nonneg _)) (abs_nonneg _)

end Passage

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @node_range
#check @Passage.active
#check @Passage.claim_bound
#print axioms node_range
#print axioms Passage.active
#print axioms Passage.claim_bound
