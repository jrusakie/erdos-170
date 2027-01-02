module

public import Ruler170.RationalRows
public import Ruler170.TrialFunctions

/-!
# Reduction of all sample tests to rational intervals and row sums

Each test on a rectangle is the sum of two one-variable tests. Both
orientations of the difference are explicit. A bound on the derivative
of the spline is unnecessary, even along a diagonal meeting a jump.
-/

@[expose] public section
open Set Matrix
noncomputable section

namespace Ruler170.PolynomialTrial
open Stationary Stationary.Mesh

def aRef : ℚ := 0.6266007736100923862551236322077038007956727214800062929
def bRef : ℚ := 0.160197160517235491630022977709940886996095991
def massRef : ℚ := 1.56101782110329920343813586785035540358191931

theorem cast_a : (aRef : ℝ) = a₀ := Rat.cast_ofScientific _ _ _
theorem cast_b : (bRef : ℝ) = b₀ := Rat.cast_ofScientific _ _ _
theorem cast_mass : (massRef : ℝ) = centre := Rat.cast_ofScientific _ _ _

def dxQ : ℚ := (1-bRef)/400

def nodeQ (i : Idx) : ℚ := bRef + i.val*dxQ + dxQ/2

def diffQ : Side → Idx → Idx → ℚ
  | .primal, i, j => nodeQ j - nodeQ i
  | .dual, i, j => nodeQ i - nodeQ j

def matQ (k : Side) (f : Spline) : ArrayQ :=
  fun i j ↦ dxQ * (f.tape.atQ (diffQ k i j) + f.tape.atQ (nodeQ i + nodeQ j))

theorem cast_dx : (dxQ : ℝ) = dx b₀ := by
  unfold dxQ dx
  push_cast
  rw [cast_b]

theorem cast_node (i : Idx) : (nodeQ i : ℝ) = node i := by
  unfold nodeQ node left
  push_cast
  rw [cast_b,cast_dx]

theorem cast_diff (k : Side) (i j : Idx) :
    (diffQ k i j : ℝ) = diff k (node i) (node j) := by
  cases k <;> simp only [diff,diffQ,Rat.cast_sub,cast_node]

theorem cast_mat (k : Side) (f : Spline) : promoteMatrix (matQ k f) = mat k f.F := by
  ext i j
  simp only [promoteMatrix,Matrix.of_apply,matQ,Rat.cast_mul,Rat.cast_add,← Spline.rat,
    cast_dx,cast_diff,cast_node,mat,sample,kernel]

def Probe (f : Spline) (x d e : ℚ) : Prop :=
  (f.tape.sub (.num (f.tape.atQ x))).Small (x-dxQ-2*d) (x+dxQ+2*d) e

theorem Probe.sound {f : Spline} {x d e : ℚ} (h : Probe f x d e)
    (u : ℝ) (hu : |u-x| ≤ dx b₀ + 2*(d : ℝ)) : |f.F u - f.F x| ≤ (e : ℝ) := by
  have H := abs_le.mp hu
  have K : u ∈ Icc ((x-dxQ-2*d : ℚ) : ℝ) ((x+dxQ+2*d : ℚ) : ℝ) := by
    push_cast
    rw [cast_dx]
    constructor <;> linarith
  have E := Tape.Small.sound h u K
  rw [Tape.run_sub,Tape.run_num,← Spline.rat] at E
  exact E

structure Deviations where
  minus : ArrayQ
  plus : ArrayQ

structure Deviations.Check (e : Deviations) (k : Side) (f : Spline) (d U : ℚ) : Prop where
  minus : ∀ i j, Probe f (diffQ k i j) d (e.minus i j)
  plus : ∀ i j, Probe f (nodeQ i + nodeQ j) d (e.plus i j)
  rows : ∀ i, ∑ j, (e.minus i j + e.plus i j) ≤ U

theorem Deviations.Check.promote {e : Deviations} {k : Side} {f : Spline} {d U : ℚ}
    (h : e.Check k f d U) : Oscillation k f.F d U := by
  refine ⟨fun i j ↦ (e.minus i j : ℝ) + e.plus i j,fun i ↦ ?_,?_⟩
  · have H : ((∑ j, (e.minus i j + e.plus i j) : ℚ) : ℝ) ≤ U := Rat.cast_le.mpr (h.rows i)
    push_cast at H
    exact H
  intro i j t y ht hy
  have A := abs_le.mp ht
  have B := abs_le.mp hy
  have L := (h.minus i j).sound (diff k t y) (by
    rw [cast_diff,abs_le]
    cases k <;> simp only [diff] <;> constructor <;> linarith)
  have R := (h.plus i j).sound (t+y) (by
    rw [Rat.cast_add,cast_node,cast_node,abs_le]
    constructor <;> linarith)
  rw [cast_diff] at L
  rw [Rat.cast_add,cast_node,cast_node] at R
  rw [sample,kernel,kernel,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add L R)

structure Samples where
  forward : Proposal
  reverse : Proposal
  fixed : Deviations
  moving : Side → Deviations

structure Samples.Tests (m : Samples) (f : Spline) : Prop where
  height : f.tape.Small bRef 1 1.6
  forward : m.forward.Check (matQ .primal f) aRef 2.769
  reverse : m.reverse.Check (matQ .dual f) aRef 1.6385
  fixed : m.fixed.Check .primal f 0 5.86
  moving : ∀ k, (m.moving k).Check k f 0.0001 6.12

theorem Samples.Tests.promote {m : Samples} {f : Spline}
    (h : m.Tests f) (hf : f.Valid bRef) : Mesh.Tests f.F := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [Rat.cast_ofScientific] using hf.height (by norm_num) h.height
  · have P := h.forward.promote (Q := 6.02) (by norm_num) (by norm_num [aRef]) (by norm_num)
      (by norm_num) (by norm_num [aRef])
    simpa only [cast_a,cast_mat,Rat.cast_ofScientific] using P
  · have P := h.reverse.promote (Q := 4.22) (by norm_num) (by norm_num [aRef]) (by norm_num)
      (by norm_num) (by norm_num [aRef])
    simpa only [cast_a,cast_mat,Rat.cast_ofScientific] using P
  · simpa only [Rat.cast_zero,Rat.cast_ofScientific] using h.fixed.promote
  · intro k
    simpa only [Rat.cast_ofScientific] using (h.moving k).promote

end Ruler170.PolynomialTrial

#print axioms Ruler170.PolynomialTrial.Samples.Tests.promote
