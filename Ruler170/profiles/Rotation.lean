module

public import Ruler170.Witness
/-!
# Exact trigonometric quadrature certificate at rational rotations

The continuation functions expose integer constructors for kernel
reduction. Their two identity lemmas immediately remove them in proofs.
-/
@[expose] public section
namespace Ruler170.Example.Rotation

def L : ℤ := 256000
def P (k : ℕ) : ℤ := 2247 * k
def C (k : ℕ) := L^2 - (P k)^2
def S (k : ℕ) := 2 * L * P k
def D (k : ℕ) := L^2 + (P k)^2

abbrev Triple := ℤ × ℤ × ℤ

def strictNat (n : ℕ) (f : ℕ → Triple) : Triple :=
  match n with
  | 0 => f 0
  | r+1 => f (r+1)
def strictInt (n : ℤ) (f : ℤ → Triple) : Triple :=
  match n with
  | Int.ofNat v => strictNat v (fun j ↦ f (Int.ofNat j))
  | Int.negSucc v => strictNat v (fun j ↦ f (Int.negSucc j))

theorem strictNat_eq (n : ℕ) (f : ℕ → Triple) : strictNat n f = f n := by
  cases n <;> rfl
theorem strictInt_eq (n : ℤ) (f : ℤ → Triple) : strictInt n f = f n := by
  cases n <;> simp only [strictInt,strictNat_eq]
def step (k i : ℕ) (u : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let a := C k * u.1 - S k * u.2.1
  let b := S k * u.1 + C k * u.2.1
  strictInt a fun x ↦ strictInt b fun y ↦
    strictInt (D k * u.2.2 + v i * (y-D k*u.2.1)) fun w ↦ (x,y,w)

def rot (k n : ℕ) : ℤ × ℤ × ℤ :=
  Nat.rec (motive:=fun _ ↦ ℤ × ℤ × ℤ) (1,0,0) (step k) n

def checkRow (k n : ℕ) (h : ℤ) : Prop :=
  h*k*D k^n ≤ 10*(rot k n).2.2 ∧ 10*(rot k n).2.2 < (h+1)*k*D k^n
instance (k n : ℕ) (h : ℤ) : Decidable (checkRow k n h) := by unfold checkRow; infer_instance

theorem rot_zero (k : ℕ) : rot k 0 = (1,0,0) := rfl
theorem rot_succ (k i : ℕ) : rot k (i+1) = step k i (rot k i) := rfl

set_option maxRecDepth 8192
theorem row1 : checkRow 1 256 (-2735141) := by decide +kernel
theorem row2 : checkRow 2 256 395321 := by decide +kernel
theorem row3 : checkRow 3 256 457307 := by decide +kernel

end Ruler170.Example.Rotation
#print axioms Ruler170.Example.Rotation.row1
#print axioms Ruler170.Example.Rotation.row2
#print axioms Ruler170.Example.Rotation.row3
