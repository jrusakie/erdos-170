module

public import Ruler170.TreeTurnGrid
public import Ruler170.GramMask

/-!
# Testing signed samples in parallel

The norm limit comes from the input columns, independently of the bits
seen by the mask. A negative high coefficient is ruled out before taking
the natural value. A negative low coefficient cannot borrow from a higher
one by the uniqueness theorem for signed digits.
-/

@[expose] public section
open Finset Ruler170.Gram.Digits

namespace Ruler170.Branches.Trees.Turn

def radix : ℕ := 2^160

structure Word where
  val : ℤ
  lim : ℤ

namespace Word

def Rep (w : Word) (f : ℕ → ℤ) : Prop :=
  w.val = pack radix 201 f ∧ ∀ j < 201, |f j| ≤ w.lim

def accept (w : Word) : Bool :=
  decide (w.lim < 2^159) && decide (0 ≤ w.val) &&
    (w.val.toNat &&& mask radix 201 159 == w.val.toNat)

def const (a : ℤ) : Word := ⟨a * (ones radix 201:ℤ), |a|⟩
def below (k : ℕ) : Word := ⟨ones radix (min 201 k), 1⟩
def add (u v : Word) : Word := ⟨u.val+v.val, u.lim+v.lim⟩
def sub (u v : Word) : Word := ⟨u.val-v.val, u.lim+v.lim⟩
def scale (a : ℤ) (u : Word) : Word := ⟨a*u.val, |a| * u.lim⟩

variable {u v : Word} {f g : ℕ → ℤ}

theorem Rep.nonneg (h : u.Rep f) (test : u.accept = true) : ∀ j < 201, 0 ≤ f j := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  obtain ⟨⟨size,pos⟩,bits⟩ := test
  obtain ⟨r,d⟩ := masked_bound (w := 160) (t := 159) (by decide) (by decide) bits
  let x (i : ℕ) : ℤ := Gram.Digits.digit radix u.val.toNat i
  have E : pack radix 201 x = pack radix 201 f := by
    change u.val.toNat < radix^201 at r
    unfold x
    rw [← cast_packNat,recover,Nat.mod_eq_of_lt r,Int.toNat_of_nonneg pos,h.1]
  have F : ∀ i < 201, f i + 0 = x i := by
    apply read_shifted (by decide : (0:ℤ) < (radix:ℤ))
    · intro i hi
      have m := (h.2 i hi).trans_lt size
      rw [add_zero]
      exact (mul_lt_mul_of_pos_left m (by decide : (0:ℤ) < 2)).trans_le (by decide)
    · intro i hi
      have a : x i < (2:ℤ)^159 := by
        unfold x radix
        exact_mod_cast d i hi
      constructor
      · exact Int.natCast_nonneg _
      exact (mul_lt_mul_of_pos_left a (by decide : (0:ℤ) < 2)).trans_le (by decide)
    simpa only [add_zero,E] using (Int.ModEq.refl (n := (radix:ℤ)^201) (pack radix 201 x))
  intro i hi
  rw [← add_zero (f i),F i hi]
  exact Int.natCast_nonneg _

theorem rep_const (a : ℤ) : (const a).Rep (fun _ ↦ a) := by
  refine ⟨?_,fun _ _ ↦ le_rfl⟩
  simp only [const,ones_eq (by decide : 1 < radix),cast_packNat,pack,Nat.cast_one,one_mul,mul_sum]

theorem rep_below (k : ℕ) : (below k).Rep (fun j ↦ if j < k then 1 else 0) := by
  refine ⟨?_,fun j _ ↦ ?_⟩
  · have eq : (range 201).filter (fun j ↦ j < k) = range (min 201 k) := by
      ext i
      simp only [mem_filter,mem_range,lt_min_iff]
    simp only [below,ones_eq (by decide : 1 < radix),cast_packNat,pack,Nat.cast_one,one_mul,
      ite_mul,zero_mul,← sum_filter,eq]
  simp only [below]
  split <;> decide

theorem Rep.add (a : u.Rep f) (b : v.Rep g) : (u.add v).Rep (fun j ↦ f j + g j) := by
  refine ⟨?_,fun j hj ↦ (abs_add_le _ _).trans (add_le_add (a.2 j hj) (b.2 j hj))⟩
  simp only [Word.add,a.1,b.1,pack,add_mul,sum_add_distrib]

theorem Rep.sub (a : u.Rep f) (b : v.Rep g) : (u.sub v).Rep (fun j ↦ f j - g j) := by
  refine ⟨?_,fun j hj ↦ (abs_sub _ _).trans (add_le_add (a.2 j hj) (b.2 j hj))⟩
  simp only [Word.sub,a.1,b.1,pack_sub]

theorem Rep.scale (a : u.Rep f) (z : ℤ) : (scale z u).Rep (fun j ↦ z * f j) := by
  refine ⟨?_,fun j hj ↦ ?_⟩
  · simp only [Word.scale,a.1,pack,mul_assoc,mul_sum]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (a.2 j hj) (abs_nonneg z)

end Word
end Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Turn
#check @Word.Rep.nonneg
#print axioms Word.Rep.nonneg
#print axioms Word.rep_below
#print axioms Word.Rep.scale
