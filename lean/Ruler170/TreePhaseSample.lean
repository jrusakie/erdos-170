module

public import Ruler170.TreeCosInt

/-!
# Signed cosine sums with rational affine phases

All samples use a common denominator for the phase. The approximation
falls back to the full range of cosine outside the interval of validity.
This keeps the soundness theorem independent of the chosen frequencies.
-/

@[expose] public section
open Real Set

namespace Ruler170.Branches.Trees.Phases
open CosInt

def R : ℕ := 10^10 * 2^53

structure Term where
  c : ℤ
  t : ℕ
  z : ℤ

abbrev Series := List Term

def lower (c p : ℤ) (q : ℕ) : ℤ :=
  if p.natAbs ≤ 64*q then c * cosine p.natAbs q - (c.natAbs:ℤ)*tol
  else -((c.natAbs:ℤ)*S)

def Term.atNode (d : Term) (N j : ℕ) : ℤ :=
  lower d.c ((d.t:ℤ)*j - d.z*N) (R*N)

def Term.curv (d : Term) : ℕ := d.c.natAbs*d.t^2

def sumAt (L : Series) (N j : ℕ) : ℤ := (L.map (fun d ↦ d.atNode N j)).sum
def curv (L : Series) : ℕ := (L.map Term.curv).sum

noncomputable section

def node (N j : ℕ) : ℝ := (j:ℝ)/N

def Term.eval (d : Term) (x : ℝ) : ℝ :=
  (d.c:ℝ)*cos (((d.t:ℝ)*x-d.z)/R)

def eval (L : Series) (x : ℝ) : ℝ := (L.map (fun d ↦ d.eval x)).sum

theorem Rpos : 0 < (R:ℝ) := by unfold R; positivity

theorem lower_le (c p : ℤ) {q : ℕ} (hq : 0 < q) :
    (lower c p q:ℝ) ≤ (S:ℝ)*((c:ℝ)*cos ((p:ℝ)/q)) := by
  have v : 0 < (q:ℝ) := by exact_mod_cast hq
  unfold lower
  split_ifs with h
  · have a := cosine_error hq h
    rw [Even.cast_abs,← abs_of_pos v,← abs_div,cos_abs] at a
    have e := mul_le_mul_of_nonneg_left a (abs_nonneg (c:ℝ))
    rw [← abs_mul] at e
    push_cast
    linear_combination le_of_abs_le e
  have b := mul_le_mul_of_nonneg_left (abs_cos_le_one ((p:ℝ)/q)) (abs_nonneg (c:ℝ))
  rw [← abs_mul,mul_one] at b
  push_cast
  linear_combination (S:ℝ) * (abs_le.mp b).1

theorem Term.atNode_le (d : Term) {N : ℕ} (h : 0 < N) (j : ℕ) :
    (d.atNode N j:ℝ) ≤ (S:ℝ)*d.eval (node N j) := by
  have r := Rpos
  have n : 0 < (N:ℝ) := by exact_mod_cast h
  have e := lower_le d.c ((d.t:ℤ)*j - d.z*N) (q := R*N) (by unfold R; positivity)
  have f : (((d.t:ℤ)*j-d.z*N:ℤ):ℝ) / ((R*N:ℕ):ℝ) =
      ((d.t:ℝ)*node N j-d.z)/R := by
    unfold node
    push_cast
    field_simp
  rw [f] at e
  exact e

theorem Term.bend (d : Term) : Bend d.eval ((d.curv:ℝ)/(R:ℝ)^2) := by
  have e := (Bend.cosine (d.c:ℝ)).affine ((d.t:ℝ)/R) 0 (-(d.z:ℝ)/R)
  have u : d.eval = (fun x : ℝ ↦ (d.c:ℝ) * cos (d.t / (R:ℝ)*(x-0)+ -(d.z:ℝ)/R)) := by
    funext x
    unfold eval
    rw [sub_div,neg_div,sub_zero,div_mul_eq_mul_div,sub_eq_add_neg]
  rw [u]
  convert e using 1
  unfold Term.curv
  rw [Nat.cast_mul,Nat.cast_pow,Even.cast_abs,div_pow,mul_div_assoc]

theorem sumAt_le (L : Series) {N : ℕ} (h : 0 < N) (j : ℕ) :
    (sumAt L N j:ℝ) ≤ (S:ℝ)*eval L (node N j) := by
  unfold sumAt eval
  induction L with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons,List.sum_cons,Int.cast_add,mul_add]
    exact add_le_add (d.atNode_le h j) ih

theorem bend (L : Series) : Bend (eval L) ((curv L:ℝ)/(R:ℝ)^2) := by
  unfold eval curv
  induction L with
  | nil => simpa using Bend.const 0
  | cons d ds ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div]
    exact d.bend.add ih

end
end Ruler170.Branches.Trees.Phases

open Ruler170.Branches.Trees.Phases
#check @sumAt_le
#check @bend
#print axioms lower_le
#print axioms sumAt_le
#print axioms bend
