module

public import Ruler170.LaplaceFacet

/-! De cuatro proyecciones a un disco para el mismo P. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set

namespace Ruler170.Harmonic.Laplace
open SparseRulers Ruler170.Branches.Trees.RootArc

namespace Coupling

open Ruler170.Borel Ruler170.Branches.Trees.Turn Spline

/-- Coordenadas a lo largo de (a,b) y de (-b,a), de igual longitud. -/
structure Box where
  a : ℤ
  b : ℤ
  l : ℤ
  r : ℤ
  u : ℤ
  v : ℤ

def Box.accept (q : Box) (p : Support) := decide
  (0 < q.a^2+q.b^2 ∧ 0 ≤ p.k ∧ 0 ≤ p.d ∧ 0 ≤ p.e ∧
   p.p.x^2+p.p.y^2-p.k*p.d ≤ p.e^2 ∧
   p.d*(q.a^2+q.b^2) ≤ p.k*(q.l*q.r+q.u*q.v) ∧
   2*p.p.x*(q.a^2+q.b^2) = p.k*((q.l+q.r)*q.a-(q.u+q.v)*q.b) ∧
   2*p.p.y*(q.a^2+q.b^2) = p.k*((q.l+q.r)*q.b+(q.u+q.v)*q.a))

theorem rectangle {a b l r u v k d x y : ℝ} {z : ℂ}
    (m : 0 < a^2+b^2) (e : 0 ≤ k) (p : d*(a^2+b^2) ≤ k*(l*r+u*v))
    (sx : 2*x*(a^2+b^2) = k*((l+r)*a-(u+v)*b))
    (sy : 2*y*(a^2+b^2) = k*((l+r)*b+(u+v)*a))
    (left : l ≤ plane a b z) (right : plane a b z ≤ r)
    (low : u ≤ plane (-b) a z) (high : plane (-b) a z ≤ v) :
    k*‖z‖^2+d ≤ 2*plane x y z := by
  have t := mul_nonneg (sub_nonneg.mpr left) (sub_nonneg.mpr right)
  have w := mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high)
  apply le_of_mul_le_mul_right _ m
  rw [Complex.sq_norm,Complex.normSq_apply]
  unfold plane at t w ⊢
  linarith only [mul_nonneg e (add_nonneg t w),p,
    congrArg (· * z.re) sx,congrArg (· * z.im) sy]

theorem Box.issue {q : Box} {s : Support} {μ : Measure ℝ}
    (c : q.accept s = true)
    (l : Facet.Holds ⟨s.j,⟨q.a,q.b⟩,q.l⟩ μ)
    (r : Facet.Holds ⟨s.j,⟨-q.a,-q.b⟩,-q.r⟩ μ)
    (u : Facet.Holds ⟨s.j,⟨-q.b,q.a⟩,q.u⟩ μ)
    (v : Facet.Holds ⟨s.j,⟨q.b,-q.a⟩,-q.v⟩ μ) : s.Holds μ := by
  obtain ⟨a,k,d,e,t,g,x,y⟩ := of_decide_eq_true c
  simp only [Facet.Holds,Int.cast_neg] at l r u v
  refine ⟨by exact_mod_cast d,by exact_mod_cast e,?_,?_⟩
  · rw [Complex.sq_norm,Complex.normSq_apply,Gaussian.val_x,Gaussian.val_y]
    exact_mod_cast (show s.p.x*s.p.x+s.p.y*s.p.y-s.k*s.d ≤ s.e^2 by
      simpa only [_root_.sq] using t)
  rw [Gaussian.val_x,Gaussian.val_y]
  refine rectangle (a := q.a) (b := q.b) (r := q.r) (v := q.v)
    (by exact_mod_cast a) (by exact_mod_cast k) (by exact_mod_cast g)
    (by exact_mod_cast x) (by exact_mod_cast y) l.le ?_ u.le ?_
  · unfold plane at r ⊢
    linarith only [r]
  unfold plane at v ⊢
  linarith only [v]

end Coupling
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace.Coupling
#check @Box.issue
#print axioms rectangle
#print axioms Box.issue
