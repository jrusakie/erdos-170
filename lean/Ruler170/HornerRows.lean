module

public import Ruler170.TrialArea

/-!
# Arithmetic on finite coefficient rows

The same operations work for a polynomial in a real variable and for a
polynomial whose coefficients are themselves polynomials in a shift.
The rows have ordinary executable operations. An interpretation in the
reals is used only in the statements and proofs of the laws.
-/

@[expose] public section
namespace Ruler170.Exact

inductive Row (A : Type)
  | nil
  | cons (a : A) (tail : Row A)

namespace Row

variable {A B : Type}

def join [Add A] : Row A → Row A → Row A
  | .nil, g => g
  | f, .nil => f
  | .cons a f, .cons b g => .cons (a+b) (join f g)

def scale [Mul A] (c : A) : Row A → Row A
  | .nil => .nil
  | .cons a f => .cons (c*a) (scale c f)

def opposite [Neg A] : Row A → Row A
  | .nil => .nil
  | .cons a f => .cons (-a) (opposite f)

def times [Add A] [Mul A] [Zero A] : Row A → Row A → Row A
  | .nil, _ => .nil
  | .cons a f, g => join (scale a g) (.cons 0 (times f g))

instance : Zero (Row A) := ⟨nil⟩
instance [Add A] : Add (Row A) := ⟨join⟩
instance [Neg A] : Neg (Row A) := ⟨opposite⟩
instance [Add A] [Mul A] [Zero A] : Mul (Row A) := ⟨times⟩

def scalar (a : A) : Row A := .cons a .nil

def plug [Add B] [Mul B] [Zero B] (f : A → B) (x : B) : Row A → B
  | .nil => 0
  | .cons a g => f a + x * plug f x g

def power [Mul A] (u a : A) : ℕ → A
  | 0 => u
  | n+1 => power u a n * a

/-- Integrate a row from `l` to `r`. The parameter `n` is the starting degree. -/
def primitive [Add A] [Mul A] [Zero A] [Neg A] (ofQ : ℚ → A) (l r : A) :
    ℕ → Row A → A
  | _, .nil => 0
  | n, .cons a f =>
    a * (power (ofQ 1) r (n+1) + -power (ofQ 1) l (n+1)) * ofQ ((n+1:ℚ)⁻¹) +
      primitive ofQ l r (n+1) f

end Row

abbrev Poly := Row ℚ

structure Meaning (A : Type) [Zero A] [Add A] [Mul A] [Neg A] where
  read : A → ℝ
  nil : read 0 = 0
  add : ∀ a b, read (a+b) = read a + read b
  mul : ∀ a b, read (a*b) = read a * read b
  neg : ∀ a, read (-a) = -read a

namespace Meaning

noncomputable def rational : Meaning ℚ :=
  ⟨fun r ↦ r,Rat.cast_zero,Rat.cast_add,Rat.cast_mul,Rat.cast_neg⟩

variable {A B : Type} [Zero A] [Add A] [Mul A] [Neg A]
    [Zero B] [Add B] [Mul B] [Neg B]
variable (M : Meaning A) (x : ℝ)

noncomputable def val (f : Row A) (t : ℝ) := f.plug M.read t

theorem val_nil : M.val .nil x = 0 := rfl
theorem val_cons (a : A) (f : Row A) : M.val (.cons a f) x = M.read a + x * M.val f x := rfl

theorem val_scalar (a : A) : M.val (.scalar a) x = M.read a := by
  rw [Row.scalar,val_cons,val_nil,mul_zero,add_zero]

theorem val_join (f g : Row A) : M.val (f.join g) x = M.val f x + M.val g x := by
  induction f generalizing g with
  | nil => simp only [Row.join,val_nil,zero_add]
  | cons a f ih =>
    cases g with
    | nil => simp only [Row.join,val_nil,add_zero]
    | cons b g =>
      rw [Row.join,val_cons,M.add,ih,val_cons,val_cons]
      ring

theorem val_scale (a : A) (f : Row A) : M.val (f.scale a) x = M.read a * M.val f x := by
  induction f with
  | nil => simp only [Row.scale,val_nil,mul_zero]
  | cons b f h =>
    rw [Row.scale,val_cons,M.mul,h,val_cons]
    ring

theorem val_times (f g : Row A) : M.val (f.times g) x = M.val f x * M.val g x := by
  induction f with
  | nil => simp only [Row.times,val_nil,zero_mul]
  | cons a f h =>
    rw [Row.times,val_join,val_scale,val_cons,M.nil,h,val_cons]
    ring

theorem val_opp (f : Row A) : M.val f.opposite x = -M.val f x := by
  induction f with
  | nil => simp only [Row.opposite,val_nil,neg_zero]
  | cons a f h =>
    rw [Row.opposite,val_cons,M.neg,h,val_cons]
    ring

noncomputable def atPoint : Meaning (Row A) :=
  ⟨fun p ↦ M.val p x,rfl,M.val_join x,M.val_times x,M.val_opp x⟩

theorem plug (N : Meaning B) (f : A → B) (h : ∀ a, N.read (f a) = M.read a)
    (b : B) (u : Row A) : N.read (u.plug f b) = M.val u (N.read b) := by
  induction u with
  | nil => exact N.nil
  | cons a u ih => rw [Row.plug,N.add,N.mul,h,ih,val_cons]

theorem power (u a : A) (h : M.read u = 1) (n : ℕ) :
    M.read (Row.power u a n) = M.read a ^ n := by
  induction n with
  | zero => rw [Row.power,pow_zero,h]
  | succ n ih => rw [Row.power,M.mul,ih,pow_succ]

theorem continuous (p : Row A) : Continuous (M.val p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact continuous_const.add (continuous_id.mul ih)

end Meaning
end Ruler170.Exact
