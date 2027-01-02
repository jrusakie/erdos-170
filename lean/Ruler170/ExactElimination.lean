module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Tactic

/-!
# Rational elimination by columns

Let X solve the columns already visited, and let P = I - A X. For the
next column a_i, put d = P a_i and v = e_i - X a_i. A row of X not yet
visited vanishes, so v_i = 1. Thus d = A v is nonzero for injective A.
Use the row d^t P / (d^t d) to make two rank-one updates to X and P.
The program never has to decide a pivot over the reals.
-/

@[expose] public section
open Matrix Finset

namespace Ruler170.Exact
namespace Elimination

abbrev Vec (n : ℕ) := Fin n → ℚ
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

variable {n : ℕ}

/-- Materialize all entries before proceeding to the next update.
The continuation receives lookups into an array, even in the interpreter. -/
@[noinline] def tabulate {A B : Type} (f : Fin n → A) (k : (Fin n → A) → B) : B :=
  let v := Vector.ofFn f
  k fun i ↦ v[i.val]

theorem tabulate_eq {A B : Type} (f : Fin n → A) (k : (Fin n → A) → B) :
    tabulate f k = k f := by
  unfold tabulate
  apply congrArg k
  funext i
  simp

@[noinline] def tabMatrix {B : Type} (M : Sq n) (k : Sq n → B) : B :=
  let v := Vector.ofFn (fun i ↦ Vector.ofFn (M i))
  k (Matrix.of fun i j ↦ v[i.val][j.val])

theorem tabMatrix_eq {B : Type} (M : Sq n) (k : Sq n → B) : tabMatrix M k = k M := by
  unfold tabMatrix
  apply congrArg k
  ext i j
  simp

def addRank (X : Sq n) (v r : Vec n) : Sq n := Matrix.of fun i j ↦ X i j + v i * r j

def functional (P : Sq n) (d : Vec n) : Vec n := (d ⬝ᵥ d)⁻¹ • (d ᵥ* P)

structure State (n : ℕ) where
  X : Sq n
  P : Sq n

def column (A : Sq n) (i : Fin n) : Vec n := fun j ↦ A j i

def step (A : Sq n) (i : Fin n) (s : State n) : State n :=
  let a := column A i
  tabulate (s.P *ᵥ a) fun d ↦
  tabulate (Pi.single i (1:ℚ) - s.X *ᵥ a) fun v ↦
  tabulate (functional s.P d) fun r ↦
  tabMatrix (addRank s.X v r) fun Y ↦
  tabMatrix (addRank s.P (-d) r) fun Q ↦
  ⟨Y,Q⟩

def run (A : Sq n) : List (Fin n) → State n
  | [] => ⟨0,1⟩
  | i::is => step A i (run A is)

def inverse (A : Sq n) : Sq n := (run A (List.finRange n)).X

theorem col (A : Sq n) (i : Fin n) : A *ᵥ Pi.single i 1 = column A i := by
  rw [mulVec_single_one]
  rfl

theorem action (X : Sq n) (v r b : Vec n) :
    addRank X v r *ᵥ b = X *ᵥ b + (r ⬝ᵥ b) • v := by
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,
    addRank,of_apply,add_mul,sum_add_distrib,mul_assoc]
  rw [mul_comm _ (v i),Finset.mul_sum]

theorem pay (P : Sq n) (d b : Vec n) :
    functional P d ⬝ᵥ b = (d ⬝ᵥ d)⁻¹ * (d ⬝ᵥ (P *ᵥ b)) := by
  rw [functional,smul_dotProduct,dotProduct_mulVec,smul_eq_mul]

structure Solves (A : Sq n) (is : List (Fin n)) (s : State n) : Prop where
  prior : ∀ i ∈ is, s.X *ᵥ column A i = Pi.single i 1
  later : ∀ i ∉ is, ∀ b : Vec n, (s.X *ᵥ b) i = 0
  residue : ∀ b : Vec n, s.P *ᵥ b = b - A *ᵥ (s.X *ᵥ b)

variable {A : Sq n} {is : List (Fin n)} {s : State n}

theorem progress (h : Solves A is s) (i : Fin n) (hi : i ∉ is)
    (inj : Function.Injective A.mulVec) : Solves A (i::is) (step A i s) := by
  let a := column A i
  let v := Pi.single i (1:ℚ) - s.X *ᵥ a
  let d := s.P *ᵥ a
  let r := functional s.P d
  have E : A *ᵥ v = d := by rw [show v = _ from rfl, mulVec_sub,col]; exact (h.residue a).symm
  have V : v i = 1 := by simp [v,h.later i hi]
  have D : d ≠ 0 := by
    intro z
    have e : v = 0 := inj (by rw [E,z,mulVec_zero])
    rw [e] at V
    exact zero_ne_one V
  have F : r ⬝ᵥ a = 1 :=
    (pay _ _ _).trans (inv_mul_cancel₀ (mt dotProduct_self_eq_zero.mp D))
  have J (j : Fin n) (hj : j ∈ is) : r ⬝ᵥ column A j = 0 := by
    rw [show r = _ from rfl,pay,h.residue,h.prior _ hj,col,sub_self,dotProduct_zero,mul_zero]
  have S : step A i s = ⟨addRank s.X v r,addRank s.P (-d) r⟩ := by
    simp only [step,tabMatrix_eq,tabulate_eq,v,r,d,a]
  rw [S]
  constructor
  · intro j hj
    change addRank s.X v r *ᵥ _ = _
    rw [action]
    rcases List.mem_cons.mp hj with e|k
    · subst j
      change s.X *ᵥ a + (r ⬝ᵥ a) • v = _
      rw [F,one_smul]
      exact add_sub_cancel _ _
    rw [J _ k,zero_smul,add_zero,h.prior _ k]
  · intro j hj b
    change (addRank s.X v r *ᵥ b) j = _
    have G := not_or.mp (mt List.mem_cons.mpr hj)
    rw [action,Pi.add_apply,h.later _ G.2,Pi.smul_apply]
    have L : v j = 0 := by simp [v,h.later _ G.2,Pi.single_eq_of_ne G.1]
    rw [L,smul_zero,zero_add]
  · intro b
    change addRank s.P (-d) r *ᵥ b = b - A *ᵥ (addRank s.X v r *ᵥ b)
    rw [action,action,h.residue,mulVec_add,mulVec_smul,E,smul_neg]
    abel

theorem solve (A : Sq n) (inj : Function.Injective A.mulVec)
    (l : List (Fin n)) (hl : l.Nodup) : Solves A l (run A l) := by
  induction l with
  | nil => constructor <;> simp [run]
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp hl
    exact progress (ih b) i a inj

theorem exact_inverse (A : Sq n) (inj : Function.Injective A.mulVec) :
    inverse A * A = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec,col,one_mulVec]
  exact (solve A inj _ (List.nodup_finRange n)).prior i (by simp)

end Elimination
end Ruler170.Exact
#print axioms Ruler170.Exact.Elimination.exact_inverse
