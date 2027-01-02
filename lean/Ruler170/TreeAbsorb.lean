module

public import Ruler170.TreeRootArc

/-!
# Paying uniform residuals by two admitted scalar rows

Both residuals are bounded on the entire support, including the jumps.
The tangent at minus the upper mass and the cap pay exactly the two
constant errors. This produces a positive combination in the calculus.
-/

@[expose] public section
open Real Set
noncomputable section

namespace Ruler170.Branches.Trees
open Ruler170.Borel
variable {p : Schedule} {Γ : Context} {f g : Test} {b l r : ℝ}

namespace Rows

def empty (p : Schedule) (Γ : Context) : Rows p Γ where
  n := 0
  F := Fin.elim0
  G := Fin.elim0
  b := Fin.elim0
  w := Fin.elim0
  haveRow := fun i ↦ Fin.elim0 i
  pos := fun i ↦ Fin.elim0 i

variable (a : Rows p Γ) {u v : Test} {c : ℝ} (s : Source p Γ u v c) (w : ℝ) (hw : 0 ≤ w)

def prepend : Rows p Γ where
  n := a.n+1
  F := Fin.cons (α := fun _ ↦ Test) u a.F
  G := Fin.cons (α := fun _ ↦ Test) v a.G
  b := Fin.cons (α := fun _ ↦ ℝ) c a.b
  w := Fin.cons (α := fun _ ↦ ℝ) w a.w
  haveRow i := by
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using s
    | succ i => simpa only [Fin.cons_succ] using a.haveRow i
  pos i := by
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using hw
    | succ i => simpa only [Fin.cons_succ] using a.pos i

theorem prepend_rhs : (a.prepend s w hw).rhs = w*c + a.rhs := by
  let d := a.prepend s w hw
  exact Fin.sum_univ_succ (fun i : Fin (a.n+1) ↦ d.w i * d.b i)

theorem prepend_left (f : Test) (x : ℝ) :
    (a.prepend s w hw).diff₁ f x = a.diff₁ f x - w*u.val x := by
  let d := a.prepend s w hw
  unfold diff₁
  rw [sub_right_comm,sub_sub]
  exact congrArg (fun z : ℝ ↦ f.val x - z)
    (Fin.sum_univ_succ (fun i : Fin (a.n+1) ↦ d.w i * (d.F i).val x))

theorem prepend_right (g : Test) (x : ℝ) :
    (a.prepend s w hw).diff₂ g x = a.diff₂ g x - w*v.val x := by
  let d := a.prepend s w hw
  unfold diff₂
  rw [sub_right_comm,sub_sub]
  exact congrArg (fun z : ℝ ↦ g.val x - z)
    (Fin.sum_univ_succ (fun i : Fin (a.n+1) ↦ d.w i * (d.G i).val x))

theorem absorb (hl : l ≤ 0) (hr : r ≤ 0) :
    ∃ d : Rows p Γ, d.rhs = a.rhs + √2.43677664*l + 0.43677664*r ∧
      (∀ f x, d.diff₁ f x = a.diff₁ f x - l) ∧ (∀ g x, d.diff₂ g x = a.diff₂ g x - r) := by
  let z : ℝ := √2.43677664
  have hz : 0 < z := by unfold z; positivity
  have sq : z^2 = 2.43677664 := sq_sqrt (by norm_num)
  let t := -l/(2*z)
  have ht : 0 ≤ t := div_nonneg (neg_nonneg.mpr hl) (by positivity)
  have ht' : 0 ≤ t-r := sub_nonneg.mpr (hr.trans ht)
  have paid : t * (2 * -z) = l := by
    unfold t
    field_simp
  refine ⟨(a.prepend .cap (t-r) ht').prepend (.tangent (-z)) t ht,?_,?_,?_⟩
  · rw [prepend_rhs,prepend_rhs]
    change t * (-2 - (-z)^2) + ((t-r) * (-0.43677664) + a.rhs) =
      a.rhs + z*l + 0.43677664*r
    linear_combination z*paid + t*sq
  · intro test x
    rw [prepend_left,prepend_left]
    change a.diff₁ test x - (t-r)*0 - t*(2 * -z * 1) = _
    rw [mul_one,paid,mul_zero,sub_zero]
  · intro test x
    rw [prepend_right,prepend_right]
    change a.diff₂ test x - (t-r)*(-1) - t*1 = _
    ring

theorem positive_of_bounds (hl : l ≤ 0) (hr : r ≤ 0)
    (price : b ≤ a.rhs + √2.43677664*l + 0.43677664*r)
    (left : ∀ x ∈ Icc (0:ℝ) 1, l ≤ a.diff₁ f x)
    (right : ∀ x ∈ Icc (0:ℝ) 1, r ≤ a.diff₂ g x) :
    ∃ d : Rows p Γ, d.Positive f g b := by
  obtain ⟨d,rhs,L,R⟩ := a.absorb hl hr
  refine ⟨d,price.trans_eq rhs.symm,fun x h ↦ ?_,fun x h ↦ ?_⟩
  · rw [L]
    exact sub_nonneg.mpr (left x h)
  rw [R]
  exact sub_nonneg.mpr (right x h)

end Rows

theorem Linear.of_bounds (a : Rows p Γ) (hl : l ≤ 0) (hr : r ≤ 0)
    (price : b ≤ a.rhs + √2.43677664*l + 0.43677664*r)
    (left : ∀ x ∈ Icc (0:ℝ) 1, l ≤ a.diff₁ f x)
    (right : ∀ x ∈ Icc (0:ℝ) 1, r ≤ a.diff₂ g x) :
    Linear p Γ f g b := by
  obtain ⟨d,h⟩ := a.positive_of_bounds hl hr price left right
  exact .combine d h

end Ruler170.Branches.Trees

open Ruler170.Branches.Trees
#check @Rows.absorb
#check @Rows.positive_of_bounds
#check @Linear.of_bounds
#print axioms Rows.absorb
#print axioms Rows.positive_of_bounds
#print axioms Linear.of_bounds
