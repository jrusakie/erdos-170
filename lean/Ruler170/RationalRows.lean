module

public import Ruler170.OperatorBound

/-!
# Rational row tests with entrywise rounding

A matrix of small rationals D approximates the true sample matrix M.
The product in the test uses D. The proof pays for replacing both D
and the approximate scalar by their exact values. No linear solver,
rounding mode or choice of approximate inverse enters the proof.
-/

@[expose] public section
open Matrix
noncomputable section

namespace Ruler170.PolynomialTrial
open Stationary Stationary.Mesh

abbrev ArrayQ := Idx → Idx → ℚ

def pert (M : ArrayQ) (a : ℚ) (i j : Idx) : ℚ := (if i = j then a else 0) + M i j

def residual (M W : ArrayQ) (a : ℚ) (i j : Idx) : ℚ :=
  M i j - ∑ k, W i k * pert M a k j

def entryError : ℚ := 1e-10

structure Proposal where
  z : ℚ
  D : ArrayQ
  W : ArrayQ

structure Proposal.Check (p : Proposal) (M : ArrayQ) (a w : ℚ) : Prop where
  scalar : |a - p.z| ≤ entryError
  close : ∀ i j, |M i j - p.D i j| ≤ entryError
  rows : ∀ i, ∑ j, |p.W i j| ≤ w
  matrix : ∀ i, ∑ j, |residual p.D p.W p.z i j| ≤ 1e-7

namespace Proposal.Check

variable {p : Proposal} {M : ArrayQ} {a w : ℚ}

theorem approx (h : p.Check M a w) (i j : Idx) :
    |pert M a i j - pert p.D p.z i j| ≤ 2*entryError := by
  by_cases e : i = j
  · simp only [pert,ite_eq_left e]
    rw [show a + M i j - (p.z + p.D i j) = a-p.z + (M i j - p.D i j) by ring,two_mul]
    exact (abs_add_le _ _).trans (add_le_add h.scalar (h.close i j))
  · simp only [pert,ite_eq_right e,zero_add]
    exact (h.close _ _).trans (by norm_num [entryError])

theorem delta (h : p.Check M a w) (i j : Idx) :
    |residual M p.W a i j| ≤ |residual p.D p.W p.z i j| + (entryError + w*(2*entryError)) := by
  have E : residual M p.W a i j = residual p.D p.W p.z i j +
      ((M i j-p.D i j) - ∑ k, p.W i k * (pert M a k j - pert p.D p.z k j)) := by
    simp only [residual,mul_sub,Finset.sum_sub_distrib]
    ring
  rw [E]
  refine (abs_add_le _ _).trans (add_le_add_right ((abs_sub _ _).trans
    (add_le_add (h.close _ _) ?_)) _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have N : 0 ≤ 2*entryError := by norm_num [entryError]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.rows i) N)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.approx k j) (abs_nonneg _)

theorem exact_rows (h : p.Check M a w) (hw : w ≤ 3) (i : Idx) :
    ∑ j, |residual M p.W a i j| ≤ 0.000001 := by
  refine (Finset.sum_le_sum (fun j _ ↦ h.delta i j)).trans ?_
  rw [Finset.sum_add_distrib]
  refine (add_le_add_left (h.matrix i) _).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Idx,Fintype.card_fin,nsmul_eq_mul]
  unfold entryError
  linarith

end Proposal.Check

def promoteMatrix (M : ArrayQ) : Matrix Idx Idx ℝ := Matrix.of fun i j ↦ (M i j : ℝ)

theorem shift_entry (M : ArrayQ) (a : ℚ) (i j : Idx) :
    shifted a (promoteMatrix M) i j = (pert M a i j : ℝ) := by
  by_cases e : i = j <;> simp [shifted,promoteMatrix,pert,e]

theorem residual_cast (M W : ArrayQ) (a : ℚ) (i j : Idx) :
    (promoteMatrix M - promoteMatrix W * shifted a (promoteMatrix M)) i j =
      (residual M W a i j : ℝ) := by
  simp only [Matrix.sub_apply,Matrix.mul_apply,shift_entry,residual,Rat.cast_sub,
    Rat.cast_sum,Rat.cast_mul]
  rfl

theorem Proposal.Check.promote {p : Proposal} {M : ArrayQ} {a w : ℚ} {Q : ℝ}
    (h : p.Check M a w) (hw : w ≤ 3)
    (ha : 0.000001 < (a : ℝ)) (hp : 0 ≤ (w : ℝ)) (hq : 0 ≤ Q)
    (hc : 1 + (w : ℝ) ≤ ((a : ℝ)-0.000001)*Q) :
    Rows a w Q (promoteMatrix M) := by
  refine ⟨ha,hp,hq,hc,promoteMatrix p.W,fun i ↦ ?_,fun i ↦ ?_⟩
  · have H : ((∑ j, |p.W i j| : ℚ) : ℝ) ≤ w := by exact_mod_cast h.rows i
    simpa only [promoteMatrix,Matrix.of_apply,Rat.cast_sum,Rat.cast_abs] using H
  · have H : ((∑ j, |residual M p.W a i j| : ℚ) : ℝ) ≤ ((0.000001 : ℚ) : ℝ) := by
      exact Rat.cast_le.mpr (h.exact_rows hw i)
    simp only [residual_cast]
    simpa only [Rat.cast_sum,Rat.cast_abs,Rat.cast_ofScientific] using H

end Ruler170.PolynomialTrial

#print axioms Ruler170.PolynomialTrial.Proposal.Check.promote
