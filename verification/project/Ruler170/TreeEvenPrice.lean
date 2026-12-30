module

public import Ruler170.TreeCosAngles

/-!
# Integer tests for the lower bound of a combination

A disk pays its linear sine term and its exact quadratic cost.
For an end window a squared inequality checks the bid. The last
comparison uses 1.56102 as an upper bound because l is nonpositive.
-/

@[expose] public section
open Real Set

namespace Ruler170.Branches.Trees.Even
open Harmonic CosInt

def Disk.check (d : Disk) : Bool :=
  decide (2 ≤ d.k ∧ d.k ≤ 40 ∧ 0 < d.weight ∧
    (d.bid*d.weight + d.coeff^2) * (d.k*Fnum:ℕ) * S ≤
      -(2 * (Fden:ℤ) * (d.weight:ℤ)^2 * sineUp d.k))

def Port.check (e : Port) : Bool :=
  decide (1 ≤ e.k ∧ e.k ≤ 28 ∧ 40*e.bid^2 ≤ e.k*e.weight^2)

def Book.bids (A : Book) : ℤ :=
  (A.disks.map Disk.bid).sum + ((A.ports.map Port.bid).sum:ℕ)

def Book.budget (A : Book) (l : ℤ) : ℤ :=
  (2*10^21+156027794204*15610178219)*(A.mass:ℤ) + 10^21*A.bids +
    156102*10^16*l + 43677664*10^13*A.floor₂

def Book.paid (A : Book) (turn : Bool) (l : ℤ) : Bool :=
  A.disks.all Disk.check && A.ports.all Port.check &&
    decide (l ≤ 0 ∧ A.floor₂ ≤ 0 ∧
      -(if turn then 5194 else 1771) * 10^17 * (W:ℤ) ≤ A.budget l)

noncomputable section

theorem Disk.checked {d : Disk} (e : d.check = true) :
    d.Valid ∧ (d.bid:ℝ) ≤ d.price := by
  obtain ⟨a,b,c,h⟩ := of_decide_eq_true e
  have t := angle_pos a
  have z : (0:ℝ) < d.weight := by exact_mod_cast c
  have hs := pos
  have ht := Fpos
  have r : ((d.bid:ℝ)*d.weight + (d.coeff:ℝ)^2) * ((d.k*Fnum:ℕ):ℝ) * S ≤
      -(2 * (Fden:ℝ) * (d.weight:ℝ)^2 * sineUp d.k) := by exact_mod_cast h
  have q : ((d.bid:ℝ)*d.weight + (d.coeff:ℝ)^2) * angle d.k ≤
      -2 * (d.weight:ℝ)^2 * sin (angle d.k) := by
    have e₁ : ((d.k*Fnum:ℕ):ℝ) = angle d.k * Fden := by
      rw [angle_eq,div_mul_cancel₀ _ ht.ne']
    rw [e₁] at r
    apply (mul_le_mul_iff_left₀ (mul_pos ht hs)).mp
    linear_combination r + 2 * (Fden:ℝ) * (d.weight:ℝ)^2 * sine_upper a b
  refine ⟨⟨a,b,c⟩,?_⟩
  rw [price,box,ite_eq_right t.ne']
  field_simp
  linarith only [q]

theorem Port.checked {e : Port} (h : e.check = true) :
    e.Valid ∧ (e.bid:ℝ) ≤ e.price := by
  obtain ⟨a,b,c⟩ := of_decide_eq_true h
  refine ⟨⟨a,b⟩,?_⟩
  have d : 40*(e.bid:ℝ)^2 ≤ (e.k:ℝ)*(e.weight:ℝ)^2 := by exact_mod_cast c
  unfold price cut
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  linarith only [d]

namespace Book

private theorem disk_bids (ds : List Disk) (h : ds.all Disk.check = true) :
    ((ds.map Disk.bid).sum:ℝ) ≤ (ds.map Disk.price).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    simp only [List.map_cons,List.sum_cons,Int.cast_add]
    exact add_le_add (Disk.checked h.1).2 (ih h.2)

private theorem end_bids (es : List Port) (h : es.all Port.check = true) :
    ((es.map Port.bid).sum:ℝ) ≤ (es.map Port.price).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    exact add_le_add (Port.checked h.1).2 (ih h.2)

theorem checked {A : Book} {l : ℤ} {turn : Bool} (h : A.paid turn l = true) :
    A.Valid ∧ l ≤ 0 ∧ A.floor₂ ≤ 0 ∧
      (W:ℝ)*due turn ≤ A.price + √2.43677664*(l:ℝ) + 0.43677664*A.floor₂ := by
  rw [paid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hd,he⟩,hl,hr,q⟩ := h
  refine ⟨⟨fun d e ↦ (Disk.checked (List.all_eq_true.mp hd d e)).1,
    fun p e ↦ (Port.checked (List.all_eq_true.mp he p e)).1⟩,hl,hr,?_⟩
  have t : (A.bids:ℝ) ≤ (A.disks.map Disk.price).sum + (A.ports.map Port.price).sum := by
    rw [bids,Int.cast_add,Int.cast_natCast]
    exact add_le_add (disk_bids _ hd) (end_bids _ he)
  have f : √(2.43677664:ℝ) ≤ 1.56102 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have w := mul_le_mul_of_nonpos_right f (show (l:ℝ) ≤ 0 by exact_mod_cast hl)
  have u : (10:ℝ)^21 * ((W:ℝ)*due turn) ≤ (A.budget l:ℝ) := by
    apply le_trans _ (Int.cast_le.mpr q)
    cases turn <;> norm_num [due,W]
  unfold budget at u
  push_cast at u
  unfold price
  linear_combination u / 10^21 + t + w

end Book
end
end Ruler170.Branches.Trees.Even

open Ruler170.Branches.Trees.Even
#check @Book.checked
#print axioms Disk.checked
#print axioms Port.checked
#print axioms Book.checked
