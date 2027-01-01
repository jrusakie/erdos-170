module

public import Ruler170.LaplaceSites

/-! Precio entero de una fila acoplada de μ y su exceso. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set

namespace Ruler170.Harmonic.Laplace
open SparseRulers Ruler170.Branches.Trees.RootArc

namespace Coupling

open Ruler170.Borel Ruler170.Branches.Trees.Turn Spline

/-- k, p, d, e se escalan todos por el mismo factor. -/
structure Support where
  j : Site
  p : Gaussian
  k : ℤ
  d : ℤ
  e : ℤ
  deriving DecidableEq

structure Link where
  src : Support
  z : Gaussian

def Link.pole (f : Link) := f.src.j.pole
def Link.lhs (f : Link) := f.z.scale (2*f.src.d)
def Link.vec (f : Link) := f.z.mul f.src.p

/-- El término de la parte uniforme lleva signo positivo en el presupuesto. -/
def Link.amount (f : Link) : ℤ :=
  2 * (Spline.price (f.z.x,f.z.y) * f.src.e * f.pole.cap * 10^6 +
    f.vec.x * f.pole.value.x + f.vec.y * f.pole.value.y + 100*f.vec.weight)

def Link.cost (f : Link) : ℤ := f.amount/(10^8) + 1

noncomputable section

def Support.Holds (a : Support) (μ : Measure ℝ) :=
  Region (P μ a.j.pole.s) a.p.val a.k a.d a.e

theorem Pole.Sound.anchor_fee {b : Pole} (h : b.Sound) (u : Gaussian) :
    plane u.x u.y (anchor b.s) ≤
      ((u.x:ℝ)*b.value.x + u.y*(b.value.y:ℝ) + 100*(u.weight:ℝ)) / 10^12 := by
  have E := (le_abs_self _).trans ((plane_norm (u.x:ℝ) u.y _).trans
    (mul_le_mul_of_nonneg_left h.close (by positivity)))
  simp only [plane,Complex.sub_re,Complex.sub_im,Pole.offset] at E
  rw [Gaussian.weight,plane]
  push_cast
  linarith only [E]

variable {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)

include hf hc in
theorem Link.fee (f : Link) (h : f.src.Holds μ) :
    plane f.lhs.x f.lhs.y (Q μ f.pole.s) +
    2 * (plane (-f.vec.x) (-f.vec.y) (P μ f.pole.s * Q μ f.pole.s) -
         plane (-f.vec.x) (-f.vec.y) (anchor f.pole.s)) ≤ (f.cost:ℝ) / 10000 := by
  have hs : f.pole.Sound := f.src.j.sound
  have a : Region (P μ f.pole.s) f.src.p.val f.src.k f.src.d f.src.e := h
  have v := a.row (hs.estimate hf hc)
    (show (0:ℝ) ≤ Spline.price (f.z.x,f.z.y) by exact_mod_cast (upper_pos (f.z.x,f.z.y) 4).le)
    (sq_le (f.z.x,f.z.y))
  have p := hs.anchor_fee f.vec
  have r := (Rate.floor f.amount (show (0:ℤ) < 10^8 by decide)).2
  rw [cost,Int.cast_add,Int.cast_one]
  rw [amount] at r ⊢
  simp only [plane,vec,lhs,Gaussian.scale,Gaussian.mul,Gaussian.val_x,Gaussian.val_y] at v p r ⊢
  push_cast at v p r ⊢
  linarith only [v,p,r]
end

end Coupling
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace.Coupling
#check @Link.fee
#print axioms Pole.Sound.anchor_fee
#print axioms Link.fee
