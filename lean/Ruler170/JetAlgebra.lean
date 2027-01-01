module

public import Ruler170.JetBasis

/-!
# Finite addition, scalar multiplication and convolution
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

def shift (i : ℕ) (u : Train) : Train := u.map fun z ↦ (i+z.1,z.2)
def scale (k : ℤ) (u : Train) : Train := u.map fun z ↦ (z.1,mul k z.2)
def mix (u v : Train) : Train := u.flatMap fun p ↦ v.map (join p)

theorem read_add (u v : Train) (x : ℝ) : read (u++v) x = read u x + read v x := by
  simp [read]

theorem read_shift (i : ℕ) (u : Train) (x : ℝ) :
    read (shift i u) x = read u (x-edge i) := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    change read ((i+p.1,p.2)::shift i u) x = _
    rw [read_cons,ih,read_cons,atom,atom]
    simp only [point_add,show x-(edge i+edge p.1) = x-edge i-edge p.1 by ring,
      show edge i+edge p.1 ≤ x ↔ edge p.1 ≤ x-edge i by constructor <;> intro H <;> linarith]

theorem read_scale (k : ℤ) (u : Train) (x : ℝ) : read (scale k u) x = k*read u x := by
  induction u with
  | nil => simp [read,scale]
  | cons p u ih =>
    change read ((p.1,mul k p.2)::scale k u) x = _
    rw [read_cons,ih,read_cons,atom,atom,mul_add]
    simp only [E_mul]
    split <;> simp

theorem single_int (p : Pulse) (v : Train) (t : ℝ) :
    Integrable (fun x ↦ atom p x * read v (t-x)) := by
  induction v with
  | nil => simp [read_nil]
  | cons q v ih =>
    simp only [read_cons,mul_add]
    exact (pair_int p q t).add ih

theorem train_int (u v : Train) (t : ℝ) :
    Integrable (fun x ↦ read u x * read v (t-x)) := by
  induction u with
  | nil => simp [read_nil]
  | cons p u ih =>
    simp only [read_cons,add_mul]
    exact (single_int p v t).add ih

theorem single_conv (p : Pulse) (v : Train) (t : ℝ) :
    conv (atom p) (read v) t = read (v.map (join p)) t := by
  induction v with
  | nil => simp [conv,read_nil]
  | cons q v ih =>
    simp only [conv,read_cons,mul_add,List.map_cons]
    rw [integral_add (pair_int p q t) (single_int p v t),← atom_conv,← ih]
    rfl

theorem train_conv (u v : Train) (t : ℝ) :
    conv (read u) (read v) t = read (mix u v) t := by
  induction u with
  | nil => simp [conv,mix,read_nil]
  | cons p u ih =>
    change _ = read (v.map (join p) ++ mix u v) t
    simp only [conv,read_cons,add_mul]
    rw [integral_add (single_int p v t) (train_int u v t),read_add,← single_conv,← ih]
    rfl

end

end Ruler170.Jets
#print axioms Ruler170.Jets.train_conv
