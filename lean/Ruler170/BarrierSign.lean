module

public import Ruler170.EncloseDifferential
public import Ruler170.EncloseClosed
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Signed polynomial checks on one normalized interval

A cell that includes a close crossing can be certified by the sign
of the derivative and a single endpoint. Both endpoints are included.
-/

@[expose] public section
open Real Set
namespace Ruler170.Barrier
open Ruler170.Enclose

noncomputable def coord (i : ℤ) : ℝ := i / (unit:ℝ)

theorem coord_le {i j : ℤ} : coord i ≤ coord j ↔ i ≤ j := by
  rw [coord,coord,div_le_div_iff_of_pos_right unit_pos,Int.cast_le]

theorem coord_box {i j : ℤ} {x : ℝ} (m : x ∈ Icc (coord i) (coord j)) :
    (Box.mk i j).Holds ((unit:ℝ)*x) := by
  rw [mul_comm]
  exact ⟨(div_le_iff₀ unit_pos).mp m.1,(le_div_iff₀ unit_pos).mp m.2⟩

def trace (z : List ℤ) (i : ℤ) := enclosure ⟨i,i⟩ z

theorem trace_ok (z : List ℤ) (i : ℤ) : (trace z i).Holds (eval z (coord i)) :=
  enclosure_ok (coord_box ⟨le_rfl,le_rfl⟩) z

def positive (i j : ℤ) (z : List ℤ) : Bool :=
  if 0 ≤ (enclosure ⟨i,j⟩ z).l then true else
    let d := enclosure ⟨i,j⟩ (step z)
    decide (0 ≤ d.l ∧ 0 ≤ (trace z i).l) || decide (d.r ≤ 0 ∧ 0 ≤ (trace z j).l)

theorem eval_cont (z : List ℤ) : Continuous (eval z) :=
  continuous_iff_continuousAt.mpr fun x ↦ (eval_D z x).continuousAt

theorem positive_ok {i j : ℤ} {z : List ℤ} (h : positive i j z = true)
    {x : ℝ} (m : x ∈ Icc (coord i) (coord j)) : 0 ≤ eval z x := by
  have E := m.1.trans m.2
  have D (t : ℝ) (ht : t ∈ interior (Icc (coord i) (coord j))) :=
    enclosure_ok (coord_box (interior_subset ht)) (step z)
  rw [positive] at h
  split at h
  · rename_i e
    exact le_trans (by exact_mod_cast e) (enclosure_ok (coord_box m) z).1
  simp only [Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · have K : MonotoneOn (eval z) (Icc (coord i) (coord j)) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (eval_cont z).continuousOn
        (f' := eval (step z)) (fun t _ ↦ (eval_D z t).hasDerivWithinAt)
        (fun t ht ↦ le_trans (by exact_mod_cast a) (D t ht).1)
    exact le_trans (le_trans (by exact_mod_cast b) (trace_ok z i).1) (K ⟨le_rfl,E⟩ m m.1)
  have K : AntitoneOn (eval z) (Icc (coord i) (coord j)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (eval_cont z).continuousOn
      (f' := eval (step z)) (fun t _ ↦ (eval_D z t).hasDerivWithinAt)
      (fun t ht ↦ (D t ht).2.trans (by exact_mod_cast a))
  exact le_trans (le_trans (by exact_mod_cast b) (trace_ok z j).1) (K m ⟨E,le_rfl⟩ m.2)

def times : List ℤ → List ℤ → List ℤ
  | [],_ => []
  | a::p,q => add (mul a q) (0::times p q)

theorem eval_times (p q : List ℤ) (x : ℝ) :
    eval (times p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp only [times,eval,zero_mul]
  | cons a p ih =>
    simp only [times,eval_add,eval_mul,eval,ih,Int.cast_zero]
    ring

end Ruler170.Barrier
open Ruler170.Barrier
#check @positive_ok
#print axioms positive_ok
#print axioms eval_times
