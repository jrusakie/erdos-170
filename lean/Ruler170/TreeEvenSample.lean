module

public import Ruler170.TreeEvenPrice

/-!
# Integer lower samples and exact window costs

The lower sample has the indicated error subtracted separately
for each signed coefficient, including that of the target.
-/

@[expose] public section
open Real Set

namespace Ruler170.Branches.Trees.Even
open Harmonic CosInt RootArc

def lowerCos (c : ℤ) (k j : ℕ) : ℤ := c * sample k j - (c.natAbs:ℤ)*tol

def Disk.lower (d : Disk) (j : ℕ) : ℤ := lowerCos (2*d.coeff) d.k j

def Book.low (A : Book) (turn : Bool) (j : ℕ) : ℤ :=
  lowerCos (sign turn * W) 9 j - (A.mass:ℤ)*312129576394*10^13 +
    (A.disks.map (fun d ↦ d.lower j)).sum

def Port.count (e : Port) (a b : ℕ) : ℕ :=
  e.weight*((if 40*a < e.k*G then 1 else 0)+(if 40*G < e.k*G+40*b then 1 else 0))

def Book.count (A : Book) (a b : ℕ) : ℕ :=
  (A.ports.map (fun e ↦ e.count a b)).sum

noncomputable section

theorem lowerCos_le (c : ℤ) {k j : ℕ} (hk : k ≤ 40) (hj : j ≤ G/2) :
    (lowerCos c k j:ℝ) ≤ (S:ℝ)*((c:ℝ)*cos (angle k*(point j-1/2))) := by
  have h := mul_le_mul_of_nonneg_left (sample_error hk hj) (abs_nonneg (c:ℝ))
  rw [← abs_mul] at h
  have e := le_of_abs_le h
  unfold lowerCos
  push_cast
  linear_combination e

theorem Port.count_eq (e : Port) (a b : ℕ) :
    (e.count a b:ℝ) = 2*e.upper (point a) (point b) := by
  have h := Gpos
  have eq₁ : 40*a < e.k*G ↔ point a < cut e.k := by
    unfold point cut
    rw [div_lt_div_iff₀ h (by norm_num),mul_comm (a:ℝ)]
    exact_mod_cast Iff.rfl
  have eq₂ : 40*G < e.k*G+40*b ↔ 1-point b < cut e.k := by
    have eq : 40*G < e.k*G+40*b ↔ (40:ℝ)*G < (e.k:ℝ)*G+40*b := by norm_cast
    rw [eq]
    unfold point cut
    rw [sub_lt_iff_lt_add]
    constructor <;> intro t <;> field_simp at * <;> linarith
  unfold count upper
  simp only [eq₁,eq₂,Nat.cast_mul,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  ring

namespace Book

private theorem disks_lower {ds : List Disk} (h : ∀ d ∈ ds, d.Valid)
    {j : ℕ} (hj : j ≤ G/2) :
    (((ds.map (fun d ↦ d.lower j)).sum:ℤ):ℝ) ≤
      (S:ℝ)*(ds.map (fun d ↦ d.term (point j))).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons,List.sum_cons,Int.cast_add,mul_add]
    apply add_le_add _ (ih (fun b e ↦ h b (List.mem_cons_of_mem _ e)))
    have e := lowerCos_le (2*d.coeff) (h d List.mem_cons_self).2.1 hj
    rw [Int.cast_mul,Int.cast_ofNat] at e
    exact e

theorem low_le {A : Book} (v : A.Valid) (turn : Bool) {j : ℕ} (hj : j ≤ G/2) :
    (A.low turn j:ℝ) ≤ (S:ℝ)*A.smooth turn (point j) := by
  have e := lowerCos_le (sign turn * W) (k := 9) (by decide) hj
  rw [Int.cast_mul,Int.cast_natCast,show angle 9 = tone by norm_num [angle,RootArc.tone]] at e
  have h := disks_lower v.1 hj
  unfold low smooth signal
  rw [Int.cast_add,Int.cast_sub]
  have z : (((A.mass:ℤ)*312129576394*10^13:ℤ):ℝ) =
      (S:ℝ)*((A.mass:ℝ)*(1.56027794204+1.5610178219)) := by
    push_cast
    norm_num [S]
    ring
  rw [z]
  linear_combination e + h

theorem count_eq (A : Book) (a b : ℕ) :
    (A.count a b:ℝ) = 2*A.major (point a) (point b) := by
  unfold count major
  induction A.ports with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
    rw [e.count_eq,ih]

end Book
end
end Ruler170.Branches.Trees.Even

open Ruler170.Branches.Trees.Even
#check @Book.low_le
#check @Book.count_eq
#print axioms Book.low_le
#print axioms Book.count_eq
