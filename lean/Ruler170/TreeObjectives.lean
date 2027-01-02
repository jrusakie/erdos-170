module

public import Ruler170.TreeRetained

/-!
# Admissible objectives and reusable rows

The terminal moments include general quadratic polynomials with a
half-open window. A difference of two closed initial intervals may
have either sign. Neither must be used as an earlier hypothesis.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Branches.Trees
open Ruler170.Borel Harmonic Bernstein

open Filter
open scoped Topology

inductive Prior : Test → Test → Prop
  | low (t : ℝ) : Prior (left t) 0
  | upper (l r : ℝ) : Prior (-closed l r) 0
  | waste (l r : ℝ) : Prior 0 (-closed l r)

theorem Prior.stable {f g : Test} (j : Prior f g) : Stable f g := by
  cases j with
  | low t => exact Stable.left t
  | upper l r => exact Stable.up l r
  | waste l r => exact Stable.waste l r

inductive Objective : Test → Prop
  | none : Objective 0
  | unit : Objective massOne
  | waveAt (t : ℝ) : Objective (wave t)
  | projection (t u v : ℝ) : Objective (vector t u v)
  | lower {t : ℝ} (b : t < 1) : Objective (left t)
  | upper {t : ℝ} (b : t < 1) : Objective (right t)
  | window {l r : ℝ} (lo : 0 ≤ l) (hi : r ≤ 1) (less : l < r) : Objective (closed l r)
  | steps {t r : ℝ} (v : ℝ) (a : 0 < t) (b : 0 < r) :
      Objective (closed 0 t - v • closed 0 r)
  | quadratic {t : ℝ} {f : Test} (a : t < 1) (u v w : ℝ)
      (e : f.val = (Ico 0 t).indicator (fun x ↦ u + v*x + w*x^2)) : Objective f
  | neg {f} (j : Objective f) : Objective (-f)

theorem direct_smooth {f : Test} (a : Continuous f.val) : Direct f := by
  intro x hx
  obtain ⟨G,h⟩ := Side.some hx
  exact ⟨G,h,(a.tendsto x).mono_left h.le⟩

theorem Objective.direct {f : Test} (j : Objective f) : Direct f := by
  induction j with
  | none => exact direct_smooth continuous_const
  | unit => exact direct_smooth continuous_const
  | waveAt t => exact direct_smooth (Shape.wave_cont t)
  | projection t u v => exact direct_smooth (Shape.vector_cont t u v)
  | lower b => exact left_read b
  | upper b => exact right_read b
  | window a b c => exact closed_read a b c
  | steps v a b => exact steps_read a b
  | quadratic a u v w e => exact polynomial_read a _ (by fun_prop) e
  | neg _ ih => exact ih.neg

theorem first_objective : Objective first := by
  apply Objective.quadratic (by norm_num : (1:ℝ)/20 < 1) 0 1 0
  have e : @id ℝ = fun x ↦ 0 + 1*x + 0*x^2 := by funext x; simp
  exact congrArg (Ico (0:ℝ) (1/20)).indicator e

theorem square_objective (t : ℝ) : Objective (square t) := by
  apply Objective.quadratic (by norm_num : (1:ℝ)/20 < 1) (t^2) (-2*t) 1
  have e : (fun x : ℝ ↦ (x-t)^2) = fun x ↦ t^2 + -2*t*x + 1*x^2 := by funext x; ring
  exact congrArg (Ico (0:ℝ) (1/20)).indicator e

end Ruler170.Branches.Trees
