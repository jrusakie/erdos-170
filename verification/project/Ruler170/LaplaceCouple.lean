module

public import Ruler170.SplineHull

/-! Un disco o un semiplano para P conserva la dirección de P Q. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Harmonic.Laplace
open SparseRulers Ruler170.Branches.Trees.RootArc

namespace Coupling

/-- k = 0 admite semiplanos. Con k = 1 se obtiene el disco
    de centro p y radio e tomando d = ‖p‖² - e². -/
structure Region (P p : ℂ) (k d e : ℝ) : Prop where
  sign : 0 ≤ d
  radius : 0 ≤ e
  scale : ‖p‖^2 - k*d ≤ e^2
  inside : k*‖P‖^2 + d ≤ 2*plane p.re p.im P

variable {P Q p : ℂ} {k d e ε : ℝ}

theorem square_identity (P p : ℂ) (k d : ℝ) :
    ‖(d:ℂ) - (star p)*P‖^2 =
    (‖p‖^2 - k*d)*‖P‖^2 + d*(k*‖P‖^2 + d - 2*plane p.re p.im P) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.star_def,
    Complex.conj_re,Complex.conj_im,plane]
  ring

theorem Region.pair (a : Region P p k d e) (Q : ℂ) :
    ‖(d:ℂ)*Q - (star p)*(P*Q)‖ ≤ e*‖P*Q‖ := by
  rw [← mul_assoc,← sub_mul,norm_mul,norm_mul P Q,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg Q)
  apply le_of_sq_le_sq _ (mul_nonneg a.radius (norm_nonneg _))
  rw [square_identity P p k,mul_pow]
  exact (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos a.sign (sub_nonpos.mpr a.inside))).trans
      (mul_le_mul_of_nonneg_right a.scale (sq_nonneg _))

theorem Region.row (a : Region P p k d e) (w : ‖P‖*‖Q‖ ≤ ε)
    {x y m : ℝ} (mn : 0 ≤ m) (ms : x^2+y^2 ≤ m^2) :
    d * plane x y Q - plane (x*p.re-y*p.im) (y*p.re+x*p.im) (P*Q) ≤ m*e*ε := by
  have g := (plane_bound mn ms _).trans (mul_le_mul_of_nonneg_left (a.pair Q) mn)
  rw [norm_mul P Q,← mul_assoc m e] at g
  refine le_trans (le_of_eq ?_) (g.trans (mul_le_mul_of_nonneg_left w (mul_nonneg mn a.radius)))
  simp only [plane,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

theorem half (e0 : 0 ≤ e) (n : ‖p‖ ≤ e) (h : 0 ≤ d)
    (u : d ≤ plane p.re p.im P) : Region P p 0 (2*d) e :=
  ⟨by positivity,e0,by simpa using pow_le_pow_left₀ (norm_nonneg _) n 2,
    by simpa using mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2)⟩

theorem disk (u : ‖P - p‖ ≤ e) (h : e ≤ ‖p‖) : Region P p 1 (‖p‖^2-e^2) e := by
  have n := (norm_nonneg _).trans u
  refine ⟨sub_nonneg.mpr (pow_le_pow_left₀ n h 2),n,by linarith only,?_⟩
  have f := pow_le_pow_left₀ (norm_nonneg _) u 2
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,plane] at f ⊢
  linarith only [f]

end Coupling
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace.Coupling
#check @Region.row
#print axioms square_identity
#print axioms Region.pair
#print axioms Region.row
#print axioms half
#print axioms disk
