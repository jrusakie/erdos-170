module

public import Ruler170.TreeTurnPacked

/-!
# Reusable columns for the common grid

The recursion over naturals is only an evaluation method. Its equality
to the positional sum holds for arbitrary signed inputs.
-/

@[expose] public section
open Real Finset Ruler170.Gram.Digits

namespace Ruler170.Branches.Trees.Turn
open Harmonic CosInt

def acc (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => acc f n + f n * ((radix ^ n : ℕ) : ℤ)

theorem acc_eq (f : ℕ → ℤ) (n : ℕ) : acc f n = pack radix n f := by
  induction n with
  | zero => simp [acc,pack]
  | succ n ih => rw [acc,ih,Nat.cast_pow,pack,pack,sum_range_succ]

structure Column where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

def column (k : ℕ) : Column := ⟨acc (co k) 201,acc (si k) 201,acc (flat k) 201⟩

def ready (T : ℕ → Column) : Prop := ∀ k, T k = column k

def block (v : ℤ) : Word := ⟨v,2*(S:ℤ)⟩

theorem block_rep {v : ℤ} {f : ℕ → ℤ} {g : ℝ → ℝ}
    (h : v = acc f 201)
    (a : ∀ j ≤ 200, |(f j:ℝ)-(S:ℝ)*g (tick j)| ≤ 2*(tol:ℝ))
    (b : ∀ x, |g x| ≤ 1) : (block v).Rep f := by
  refine ⟨h.trans (acc_eq _ _),fun j hj ↦ ?_⟩
  have t := abs_sub_abs_le_abs_sub (f j:ℝ) ((S:ℝ)*g (tick j))
  rw [abs_mul,abs_of_pos pos] at t
  have e := mul_le_mul_of_nonneg_left (b (tick j)) pos.le
  have u : 2*(tol:ℝ) ≤ S := by norm_num [tol,S]
  have z : |(f j:ℝ)| ≤ 2*(S:ℝ) := by
    linarith only [t,e,u,a j (by omega)]
  change |f j| ≤ 2*(S:ℤ)
  exact_mod_cast z

variable {T : ℕ → Column} (h : ready T) {k : ℕ} (a : k ≤ 40)
include h a

theorem ready.cosine : (block (T k).x).Rep (co k) := by
  rw [h k]
  apply block_rep (g := Harmonic.c (Even.angle k)) rfl
  · intro j hj
    exact (co_error a hj).trans (by have := (Nat.cast_nonneg (α := ℝ) tol); linarith)
  exact fun _ ↦ abs_cos_le_one _

theorem ready.sine : (block (T k).y).Rep (si k) := by
  rw [h k]
  exact block_rep (g := Harmonic.d (Even.angle k)) rfl
    (fun _ hj ↦ si_error a hj) (fun _ ↦ abs_sin_le_one _)

theorem ready.score : (block (T k).z).Rep (flat k) := by
  rw [h k]
  apply block_rep (g := Harmonic.score (Even.angle k)) rfl
  · intro j hj
    exact (flat_error a hj).trans (by have := (Nat.cast_nonneg (α := ℝ) tol); linarith)
  exact fun _ ↦ abs_cos_le_one _

end Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Turn
#check @ready.sine
#print axioms acc_eq
#print axioms ready.cosine
#print axioms ready.sine
#print axioms ready.score
