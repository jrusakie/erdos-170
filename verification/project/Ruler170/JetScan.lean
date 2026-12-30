module

public import Ruler170.JetError

/-!
# Finite chain of interval tests with an explicit input and output jet
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

def xstart : ℕ := B+160103*10^39
def inner : ℕ := B+knot-10^39
def seam : ℕ := B+knot
def stop : ℕ := B+B

theorem start_value : edge xstart = 1+0.160103 := by
  exact (point_add B (160103*10^39)).trans (congrArg₂ (· + ·) edge_end
    (by norm_num [edge,B] : edge (160103*10^39) = 0.160103))
theorem inner_value : edge inner = 1+(Ruler170.Stationary.b₀ - 0.000001) := by
  have h : 10^39 ≤ B+knot := by decide
  have P := (point_add B knot).trans (congrArg₂ (· + ·) edge_end knot_eq)
  exact (edge_sub h).trans ((congrArg₂ (· - ·) P
    (by norm_num [edge,B] : edge (10^39) = 0.000001)).trans (add_sub_assoc _ _ _))
theorem seam_value : edge seam = 1+Ruler170.Stationary.b₀ := by
  rw [seam,point_add,edge_end,knot_eq]
theorem end_value : edge stop = 2 := by rw [stop,point_add,edge_end]; norm_num

structure Caps where
  left : ℤ
  last : ℤ
  right : ℤ

namespace Caps
variable (c : Caps)

def valid := c.right ≤ c.last ∧ c.last ≤ c.left

def target (x : ℝ) : ℤ :=
  if x < edge inner then c.left else if x < edge seam then c.last else c.right

def level (b : ℕ) :=
  if b ≤ inner then c.left else if b ≤ seam then c.last else c.right

theorem level_le (h : c.valid) {x : ℝ} {b : ℕ} (a : x < edge b) :
    c.level b ≤ c.target x := by
  unfold level target
  split
  · next e =>
    rw [ite_eq_left (a.trans_le (edge_le.mpr e))]
  split
  · next e =>
    rw [ite_eq_left (a.trans_le (edge_le.mpr e))]
    split <;> [exact h.2;exact le_rfl]
  split
  · exact h.1.trans h.2
  split <;> [exact h.1;exact le_rfl]

def cell (a p : Pulse) :=
  decide (a.1 ≤ p.1) && decide (p.1 ≤ stop) && decide (a.2.length ≤ 60) &&
    (decide (p.1 ≤ xstart) || check a.2 (p.1-a.1) (c.level p.1))

def step (a p : Pulse) : Pulse := (p.1,add (move (p.1-a.1) a.2) p.2)

def scan : Pulse → Train → Pulse → Bool
  | a,[],d => a == d
  | a,p::u,d => c.cell a p && scan (step a p) u d

theorem concat {a b d : Pulse} {u v : Train} (p : c.scan a u b = true)
    (q : c.scan b v d = true) : c.scan a (u++v) d = true := by
  induction u generalizing a with
  | nil =>
    rw [scan,beq_iff_eq] at p
    rwa [p,List.nil_append]
  | cons g u ih =>
    rw [scan,Bool.and_eq_true] at p
    rw [List.cons_append,scan,Bool.and_eq_true]
    exact ⟨p.1,ih p.2⟩

end Caps

end

end Ruler170.Jets
#print axioms Ruler170.Jets.Caps.concat
