module

public import Ruler170.LanesProduct
public import Ruler170.LanesReverse

/-!
# Addition and scalar multiplication without carries
-/

@[expose] public section
open Finset
namespace Ruler170.Lanes

def Reads (x : ℕ) (f : ℕ → ℕ) (b : ℕ) : Prop :=
  ∀ j < 400, digit x j = f j ∧ f j ≤ b

variable {x y a b c : ℕ} {f g : ℕ → ℕ}

theorem Reads.cut (h : Reads x f a) : Reads (x % R^400) f a := by
  intro i hi
  rw [low hi]
  exact h i hi

theorem Reads.add (p : Reads x f a) (q : Reads y g b) (size : a+b < R) :
    Reads (x+y) (fun j ↦ f j+g j) (a+b) := by
  have H (i : ℕ) (h : i < 400) : digit x i + digit y i < R := by
    rw [(p i h).1,(q i h).1]
    exact lt_of_le_of_lt (Nat.add_le_add (p i h).2 (q i h).2) size
  have E : pack 400 (fun i ↦ digit x i + digit y i) =
      x % R^400 + y % R^400 := by
    rw [← recover,← recover]
    simp only [pack,add_mul,sum_add_distrib]
  intro j hj
  refine ⟨?_,Nat.add_le_add (p j hj).2 (q j hj).2⟩
  rw [← low hj,Nat.add_mod,← E,low hj,take H hj,(p j hj).1,(q j hj).1]

theorem Reads.scale (p : Reads x f a) (size : c*a < R) :
    Reads (c*x) (fun i ↦ c*f i) (c*a) := by
  have H (i : ℕ) (h : i < 400) : c*digit x i < R := by
    rw [(p i h).1]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left c (p i h).2) size
  intro j hj
  refine ⟨?_,Nat.mul_le_mul_left c (p j hj).2⟩
  rw [← low hj,← Nat.mul_mod_mod,← recover x,multiple,low hj,take H hj,(p j hj).1]

theorem Reads.change (p : Reads x f a) (h : ∀ j < 400, f j = g j) : Reads x g a := by
  intro j hj
  rw [← h j hj]
  exact p j hj

theorem uniform {c : ℕ} (a : c < R) : Reads (c*ones 400) (fun _ ↦ c) c := by
  intro i hi
  rw [spread,take (fun _ _ ↦ a) hi]
  exact ⟨rfl,le_refl _⟩

theorem right (x i j : ℕ) :
    digit (x <<< (96*i)) j = if i ≤ j then digit x (j-i) else 0 := by
  rw [Nat.shiftLeft_eq,pow_mul,← R]
  split
  · next h =>
    have e : j = i+(j-i) := (Nat.add_sub_of_le h).symm
    conv_lhs => rw [e,← high,Nat.mul_div_cancel _ (pow_pos pos _)]
  · next h =>
    rw [← low (show j < i by omega),Nat.mul_mod_left]
    simp [digit]

theorem drop (x i j : ℕ) : digit (x >>> (96*i)) j = digit x (i+j) := by
  rw [Nat.shiftRight_eq_div_pow,pow_mul]
  exact high x i j

end Ruler170.Lanes
#print axioms Ruler170.Lanes.Reads.add
