module

public import Ruler170.ShiftSmall

/-! Dos primitivas continuas de una suma de polinomios truncados. -/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets.Ranges
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section

namespace Spline
open Ruler170.Affine.Spill

def raise (s : Train) : Train := s.map fun p ↦ (p.1,0::p.2)

def points (s : Train) : List ℝ := s.map fun p ↦ edge p.1

theorem primitive_cont (s : Train) : Continuous (read (raise s)) := by
  induction s with
  | nil => exact continuous_const
  | cons p s ih =>
    obtain ⟨i,u⟩ := p
    have H := Gap.splice_cont (z := edge i) (continuous_const (y := (0:ℝ)))
      ((E_cont (0::u)).comp (continuous_id'.sub (continuous_const (y := edge i)))) (by simp [E_zero])
    change Continuous (read ((i,0::u)::raise s))
    rw [show read ((i,0::u)::raise s) = fun x ↦
      atom (i,0::u) x + read (raise s) x from funext (read_cons _ _)]
    exact H.add ih

theorem primitive_D (s : Train) {x : ℝ} (h : x ∉ points s) :
    HasDerivAt (read (raise s)) (read s x) x := by
  induction s with
  | nil => exact hasDerivAt_const _ _
  | cons p s ih =>
    obtain ⟨i,u⟩ := p
    change x ∉ edge i :: points s at h
    simp only [List.mem_cons,not_or] at h
    have R : HasDerivAt (atom (i,0::u)) (atom (i,u) x) x := by
      have K := (E_D 0 u (x-edge i)).comp x ((hasDerivAt_id' x).sub_const (edge i))
      rw [mul_one] at K
      exact Gap.splice_deriv (u := fun _ ↦ 0) (v := fun t ↦ E u (t-edge i))
        (f := fun _ ↦ 0) (g := fun t ↦ E (0::u) (t-edge i)) h.1 (hasDerivAt_const _ _) K
    rw [read_cons]
    exact (R.add (ih h.2)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ read_cons (i,0::u) (raise s) y)

theorem tail_D (p : List ℤ) (x : ℝ) : HasDerivAt (E p) (E p.tail x) x := by
  cases p with
  | nil => exact hasDerivAt_const x (0:ℝ)
  | cons a p => exact E_D a p x

structure Data where
  head : List ℤ
  steps : Train

def value (d : Data) (x : ℝ) := (E d.head x + read (raise (raise d.steps)) x) / 10^90

def slope (d : Data) (x : ℝ) := (E d.head.tail x + read (raise d.steps) x) / 10^90

def bend (d : Data) (x : ℝ) := (E d.head.tail.tail x + read d.steps x) / 10^90

theorem value_cont (d : Data) : Continuous (value d) :=
  ((E_cont d.head).add (primitive_cont _)).div_const _

theorem slope_cont (d : Data) : Continuous (slope d) :=
  ((E_cont d.head.tail).add (primitive_cont _)).div_const _

theorem value_D (d : Data) {x : ℝ} (h : x ∉ points d.steps) :
    HasDerivAt (value d) (slope d x) x := by
  have K : x ∉ points (raise d.steps) := by
    simpa [points,raise,Function.comp_def] using h
  exact ((tail_D d.head x).add (primitive_D _ K)).div_const _

theorem slope_D (d : Data) {x : ℝ} (h : x ∉ points d.steps) :
    HasDerivAt (slope d) (bend d x) x :=
  ((tail_D d.head.tail x).add (primitive_D _ h)).div_const _

end Spline

end
end Ruler170.Jets.Ranges
open Ruler170.Jets.Ranges
#check @Spline.primitive_D
#check @Spline.value_cont
#check @Spline.slope_cont
#check @Spline.value_D
#check @Spline.slope_D
#print axioms Spline.primitive_D
#print axioms Spline.value_cont
#print axioms Spline.slope_cont
#print axioms Spline.value_D
#print axioms Spline.slope_D
