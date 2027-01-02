module

public import Ruler170.JumpIntegral
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Correlation and the reflected term of the adjoint

Only the first factor needs a vanishing sum of jumps. No ordering of the
list is required. Coincident knots, an empty list and isolated
exceptional values of the function are allowed.
-/

@[expose] public section
open Polynomial MeasureTheory Set
noncomputable section

namespace Ruler170.PolynomialTrial

def Tape.collect : {n : ℕ} → (Fin n → Tape) → Tape
  | 0, _ => .base 0
  | n+1, f => .add (f 0) (Tape.collect fun i : Fin n ↦ f i.succ)

theorem Tape.run_collect {n : ℕ} (f : Fin n → Tape) (t : ℝ) :
    (Tape.collect f).run t = ∑ i, (f i).run t := by
  induction n with
  | zero => simp [collect,run]
  | succ n ih => rw [collect,run,ih,Fin.sum_univ_succ]

structure Spline where
  n : ℕ
  j : Fin n → Jump

namespace Spline

def tape (f : Spline) : Tape := Tape.collect fun i ↦ (f.j i).right

def F (f : Spline) : ℝ → ℝ := f.tape.run

def ZeroSum (f : Spline) : Prop := ∑ i, (f.j i).p = 0

structure Valid (f : Spline) (s : ℚ) : Prop where
  sum : f.ZeroSum
  knot : ∀ i, (f.j i).cut.x ∈ Icc s 1

def flip (f : Spline) : Spline := ⟨f.n,fun i ↦ (f.j i).reflected⟩

def cross (f g : Spline) : Tape :=
  Tape.collect fun i ↦ Tape.collect fun j ↦ (f.j i).cross (g.j j)

def two (f g : Spline) : Tape := (f.flip.cross g).add (f.cross g)

variable {f g : Spline} {s : ℚ}

theorem right_sum (f : Spline) (t : ℝ) : f.F t = ∑ i, (f.j i).right.run t :=
  Tape.run_collect _ t

theorem ZeroSum.evaluate (hf : f.ZeroSum) (t : ℝ) : ∑ i, ev t (f.j i).p = 0 := by
  rw [← map_sum,hf,map_zero]

theorem ZeroSum.left_sum (hf : f.ZeroSum) (t : ℝ) : f.F t = ∑ i, (f.j i).left t := by
  simp only [Jump.left_eq,Finset.sum_sub_distrib,hf.evaluate,sub_zero,right_sum]

theorem Valid.off (hf : f.Valid s) (t : ℝ) (ht : t ∉ Icc (s : ℝ) 1) : f.F t = 0 := by
  rcases not_and_or.mp ht with h|h
  · rw [right_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have H : t < (f.j i).cut.x :=
      (not_le.mp h).trans_le (by exact_mod_cast (hf.knot i).1)
    simp [Jump.right,Tape.run,Cut.below H]
  · rw [hf.sum.left_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have H : ((f.j i).cut.x : ℝ) < t :=
      lt_of_le_of_lt (by exact_mod_cast (hf.knot i).2) (not_le.mp h)
    simp [Jump.left,Cut.above H]

theorem ZeroSum.flip (hf : f.ZeroSum) : f.flip.ZeroSum := by
  change ∑ i, -((f.j i).p.comp (-X)) = 0
  have H := congrArg (compRingHom (-X : ℚ[X])) (show ∑ i, (f.j i).p = 0 from hf)
  rw [map_sum,map_zero] at H
  rw [Finset.sum_neg_distrib]
  exact neg_eq_zero.mpr H

theorem ZeroSum.reflection (hf : f.ZeroSum) (t : ℝ) : f.flip.F t = f.F (-t) := by
  rw [right_sum,hf.left_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (f.j i).reflect_right t

theorem ZeroSum.expansion (hf : f.ZeroSum) (g : Spline) (t : ℝ) :
    (fun x ↦ f.F x * g.F (x+t)) = fun x ↦
      ∑ i, ∑ j, (f.j i).prod (g.j j) t x := by
  funext x
  rw [hf.left_sum,right_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _

theorem ZeroSum.product (hf : f.ZeroSum) (g : Spline) (t : ℝ) :
    Integrable (fun x ↦ f.F x * g.F (x+t)) := by
  rw [hf.expansion]
  exact integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (f.j i).integrable (g.j j) t

theorem ZeroSum.pair (hf : f.ZeroSum) (g : Spline) (t : ℝ) :
    (f.cross g).run t = ∫ x, f.F x * g.F (x+t) := by
  rw [hf.expansion,cross,Tape.run_collect]
  have hi (i : Fin f.n) (_ : i ∈ Finset.univ) :
      Integrable (fun x ↦ ∑ j, (f.j i).prod (g.j j) t x) :=
    integrable_finsetSum _ fun j _ ↦ (f.j i).integrable (g.j j) t
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Tape.run_collect,integral_finsetSum _ (fun j _ ↦ (f.j i).integrable (g.j j) t)]
  exact Finset.sum_congr rfl fun j _ ↦ ((f.j i).integral (g.j j) t).symm

theorem ZeroSum.turn (hf : f.ZeroSum) (g : Spline) (t : ℝ) :
    (f.flip.cross g).run t = ∫ x, f.F x * g.F (t-x) := by
  rw [hf.flip.pair,← integral_neg_eq_self (fun x ↦ f.F x * g.F (t-x)) volume]
  simp only [hf.reflection,sub_neg_eq_add,add_comm t]

theorem ZeroSum.adjoint (hf : f.ZeroSum) (g : Spline) (t : ℝ) :
    (f.two g).run t = ∫ x, f.F x * (g.F (t-x) + g.F (t+x)) := by
  have I : Integrable (fun x ↦ f.F x * g.F (t-x)) := by
    simpa only [hf.reflection,neg_neg,sub_eq_add_neg,add_comm t] using
      (hf.flip.product g t).comp_neg
  simp only [two,Tape.run,hf.turn,hf.pair,mul_add,add_comm t]
  exact (integral_add I (hf.product g t)).symm

end Spline
end Ruler170.PolynomialTrial

#print axioms Ruler170.PolynomialTrial.Spline.ZeroSum.pair
#print axioms Ruler170.PolynomialTrial.Spline.ZeroSum.adjoint
#print axioms Ruler170.PolynomialTrial.Spline.Valid.off
