module

public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Rational expressions for piecewise polynomial trials

A gate can start at its knot or immediately to the right. The point
evaluation and the polynomial of an open cell are separate operations.
An expression need not be continuous at the vertices of a partition.
-/

@[expose] public section
open Polynomial MeasureTheory Set
noncomputable section

namespace Ruler170.PolynomialTrial

/-- The coefficient map used also for bivariate polynomials. -/
def ev (t : ℝ) : ℚ[X] →+* ℝ := eval₂RingHom (algebraMap ℚ ℝ) t

@[simp] theorem ev_C (t : ℝ) (r : ℚ) : ev t (C r) = r := by
  change (C r).eval₂ (algebraMap ℚ ℝ) t = _
  rw [eval₂_C]
  rfl

@[simp] theorem ev_X (t : ℝ) : ev t X = t :=
  eval₂_X (algebraMap ℚ ℝ) t

theorem ev_comp (p q : ℚ[X]) (t : ℝ) : ev t (p.comp q) = ev (ev t q) p :=
  eval₂_comp (algebraMap ℚ ℝ)

theorem ev_rat (r : ℚ) (p : ℚ[X]) : ev r p = ((p.eval r : ℚ) : ℝ) :=
  eval₂_at_apply (algebraMap ℚ ℝ) r

theorem cont (p : ℚ[X]) : Continuous (fun t ↦ ev t p) :=
  p.continuous_eval₂ _

structure Cut where
  x : ℚ
  closed : Bool

namespace Cut

def active (c : Cut) (u : ℚ) : Bool :=
  if c.closed then decide (c.x ≤ u) else decide (c.x < u)

def onR (c : Cut) (t : ℝ) : Prop :=
  if c.closed then c.x ≤ t else c.x < t

instance onDec (c : Cut) (t : ℝ) : Decidable (c.onR t) := by
  unfold onR
  split <;> infer_instance

theorem meas (c : Cut) : MeasurableSet {t | c.onR t} := by
  by_cases h : c.closed = true
  · simp only [onR,h,ite_true]
    exact measurableSet_Ici
  · simp only [onR,ite_eq_right h]
    exact measurableSet_Ioi

theorem rat (c : Cut) (u : ℚ) : c.onR u ↔ c.active u = true := by
  cases h : c.closed <;> simp [onR,active,h]

theorem below {c : Cut} {t : ℝ} (h : t < c.x) : ¬ c.onR t := by
  unfold onR
  split
  · exact not_le.mpr h
  · exact not_lt.mpr h.le

theorem above {c : Cut} {t : ℝ} (h : c.x < t) : c.onR t := by
  unfold onR
  split
  · exact h.le
  · exact h

theorem agree {c : Cut} {l r : ℚ} {t : ℝ}
    (h : c.x ≤ l ∨ r ≤ c.x) (ht : t ∈ Ioo (l : ℝ) r) :
    c.onR t ↔ c.active ((l+r)/2) = true := by
  rw [← rat]
  have hl := ht.1
  have hr := ht.2
  push_cast
  rcases h with hu|hu
  · have H : (c.x : ℝ) ≤ l := by exact_mod_cast hu
    exact iff_of_true (above (H.trans_lt hl)) (above (by linarith))
  · have H : (r : ℝ) ≤ c.x := by exact_mod_cast hu
    exact iff_of_false (below (hr.trans_le H)) (below (by linarith))

end Cut

inductive Tape
  | base (p : ℚ[X])
  | gate (c : Cut) (p : ℚ[X])
  | add (f g : Tape)
  | mul (f g : Tape)

namespace Tape

def run : Tape → ℝ → ℝ
  | .base p, t => ev t p
  | .gate c p, t => if c.onR t then ev t p else 0
  | .add f g, t => f.run t + g.run t
  | .mul f g, t => f.run t * g.run t

def poly : Tape → ℚ → ℚ[X]
  | .base p, _ => p
  | .gate c p, q => if c.active q then p else 0
  | .add f g, q => f.poly q + g.poly q
  | .mul f g, q => f.poly q * g.poly q

def atQ (f : Tape) (q : ℚ) : ℚ := (f.poly q).eval q

def Clear : Tape → ℚ → ℚ → Prop
  | .base _, _, _ => True
  | .gate c _, l, r => c.x ≤ l ∨ r ≤ c.x
  | .add f g, l, r => f.Clear l r ∧ g.Clear l r
  | .mul f g, l, r => f.Clear l r ∧ g.Clear l r

theorem meas (f : Tape) : Measurable f.run := by
  induction f with
  | base p => exact (cont p).measurable
  | gate c p => exact Measurable.ite c.meas (cont p).measurable measurable_const
  | add f g hf hg => exact hf.add hg
  | mul f g hf hg => exact hf.mul hg

theorem rat (f : Tape) (q : ℚ) : f.run q = f.atQ q := by
  unfold atQ
  rw [← ev_rat]
  induction f with
  | base p => rfl
  | gate c p =>
    by_cases h : c.active q = true <;> simp [run,poly,c.rat,h]
  | add f g hf hg => simp only [run,poly,map_add,hf,hg]
  | mul f g hf hg => simp only [run,poly,map_mul,hf,hg]

def cell (f : Tape) (l r : ℚ) : ℚ[X] := f.poly ((l+r)/2)

theorem stable {f : Tape} {l r : ℚ} {t : ℝ} (h : f.Clear l r)
    (ht : t ∈ Ioo (l : ℝ) r) : f.run t = ev t (f.cell l r) := by
  unfold cell
  induction f with
  | base p => rfl
  | gate c p =>
    have hh := Cut.agree (c := c) (l := l) (r := r) h ht
    by_cases k : c.active ((l+r)/2) = true <;> simp [run,poly,hh,k]
  | add f g hf hg => simp only [run,poly,map_add,hf h.1,hg h.2]
  | mul f g hf hg => simp only [run,poly,map_mul,hf h.1,hg h.2]

def num (r : ℚ) := base (C r)
def sub (f g : Tape) := add f (mul (num (-1)) g)
def scale (a : ℚ) (f : Tape) := mul (num a) f

@[simp] theorem run_num (a : ℚ) (t : ℝ) : (num a).run t = a := ev_C t a

@[simp] theorem run_sub (f g : Tape) (t : ℝ) : (f.sub g).run t = f.run t - g.run t := by
  simp [sub,run,num,sub_eq_add_neg]

@[simp] theorem run_scale (a : ℚ) (f : Tape) (t : ℝ) :
    (f.scale a).run t = a*f.run t := by
  simp [scale,run,num]

end Tape
end Ruler170.PolynomialTrial

#print axioms Ruler170.PolynomialTrial.Tape.stable
#print axioms Ruler170.PolynomialTrial.Tape.rat
