module

public import Ruler170.JointPolynomial
public import Ruler170.JointTables

/-! Del cálculo entero al recinto de valor y derivada sobre la totalidad del panel. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary

theorem scale_pair {x y U V W j k : ℝ} (p : 0 < U)
    (a : |x*U| ≤ V) (b : |y*U| ≤ W)
    (l : 4*V^2 + W^2 ≤ j*U^2) (h : W^2 ≤ k*U^2) :
    4*x^2 + y^2 ≤ j ∧ y^2 ≤ k := by
  have P := sq_pos_of_pos p
  have A := pow_le_pow_left₀ (abs_nonneg _) a 2
  have B' := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs,mul_pow] at A B'
  constructor
  · apply (mul_le_mul_iff_left₀ P).mp
    linarith only [A,B',l]
  exact (mul_le_mul_iff_left₀ P).mp (B'.trans h)

theorem inspect_pair {p : Panel} (v : p.valid = true) {d m n j k : ℤ}
    (hd : (0:ℝ) < d) (hn : (0:ℝ) < n) (t : inspectPair d m n j k p = true)
    {x : ℝ} (s : x ∈ hull p) :
    4*((m:ℝ)/n + poly d p x)^2 + (rise d p x)^2 ≤ j ∧ (rise d p x)^2 ≤ k := by
  let V := magnitude (add [m*d] (mul n p.z)) * extent p
  let W := magnitude (Enclose.up p.z) * n
  let U := n*d*extent p
  have T : 4*V^2 + W^2 ≤ j*U^2 ∧ W^2 ≤ k*U^2 := of_decide_eq_true t
  have H := unit_abs v s
  have e := extent_pos v
  apply scale_pair (V := (V:ℝ)) (W := (W:ℝ)) (U := (U:ℝ))
  · simp only [U,Int.cast_mul]; positivity
  · have L := mul_le_mul_of_nonneg_right (poly_abs (add [m*d] (mul n p.z)) H) e.le
    rw [← abs_of_pos e,← abs_mul,abs_of_pos e] at L
    rw [eval_add,eval,eval,eval_mul,Int.cast_mul] at L
    simp only [V,U,Int.cast_mul,poly]
    refine le_trans (le_of_eq (congrArg (fun z : ℝ ↦ |z|) ?_)) L
    field_simp
    ring
  · have L := mul_le_mul_of_nonneg_right (poly_abs (Enclose.up p.z) H) hn.le
    rw [← abs_of_pos hn,← abs_mul,abs_of_pos hn] at L
    simp only [W,U,Int.cast_mul,rise]
    refine le_trans (le_of_eq (congrArg (fun z : ℝ ↦ |z|) ?_)) L
    field_simp
  · exact_mod_cast T.1
  exact_mod_cast T.2

theorem pieces_off (F : Panel → ℝ → ℝ) {us : List Panel} {i : ℕ} (a : chain i us = true)
    {x : ℝ} (e : x ∉ Icc (Enclose.edge i) 1) : pieces F us x = 0 := by
  induction us generalizing i with
  | nil => rfl
  | cons u us ih =>
    obtain ⟨rfl,v,b⟩ := Chain.cons a
    have r := edge_le.mpr (Chain.bounded b)
    rw [edge_end] at r
    have d : x ∉ domain u := fun h ↦ e ⟨(Chain.contains h).1,(Chain.contains h).2.trans r⟩
    rw [pieces_cons,indicator_of_notMem d,zero_add]
    exact ih b (fun h ↦ e ⟨(edge_le.mpr (Enclose.valid u v).le).trans h.1,h.2⟩)

theorem on_panel (F : Panel → ℝ → ℝ) {us : List Panel} {i : ℕ} (a : chain i us = true)
    {x : ℝ} {u : Panel} (m : u ∈ us) (e : x ∈ domain u) : pieces F us x = F u x := by
  induction us generalizing i with
  | nil => simp at m
  | cons v vs ih =>
    obtain ⟨rfl,k,b⟩ := Chain.cons a
    rw [pieces_cons]
    rcases List.mem_cons.mp m with rfl|m
    · rw [indicator_of_mem e,add_eq_left]
      by_cases W : u.r = B
      · cases vs with
        | nil => rfl
        | cons p ps =>
          have V := Chain.inside b (List.mem_cons_self (a := p))
          exact (lt_irrefl _ (V.1.trans_lt
            ((Enclose.valid p V.2.1).trans_le (V.2.2.trans_eq W.symm)))).elim
      rw [domain,ite_eq_right W] at e
      exact pieces_off F b (fun h ↦ e.2.not_ge h.1)
    have V := Chain.inside b m
    have R : v.r < B := V.1.trans_lt ((Enclose.valid u V.2.1).trans_le V.2.2)
    have h : x ∉ domain v := by
      rw [domain,ite_eq_right R.ne]
      exact fun q ↦ q.2.not_ge ((edge_le.mpr V.1).trans (Chain.contains e).1)
    rw [indicator_of_notMem h,zero_add]
    exact ih b m

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @inspect_pair
#check @pieces_off
#check @on_panel
#print axioms inspect_pair
#print axioms pieces_off
#print axioms on_panel
