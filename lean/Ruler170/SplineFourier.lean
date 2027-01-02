module

public import Ruler170.SplineCode

/-! Aplicación a las columnas de seno y coseno ya verificadas. -/

@[expose] public section
open Real Set
namespace Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Borel CosInt Ruler170.Harmonic.Laplace

open Ruler170.Harmonic Ruler170.Branches.Trees.Even

def toneRate (k : ℕ) : Rate := ⟨-(((k*Fnum:ℕ):ℤ)^2),0,(Fden:ℤ)^2⟩

def planarCode (T : ℕ → Column) (k : ℕ) (X Y : ℤ) :=
  table (block (T k).x) (block (T k).y) (toneRate k) X Y

def axisCode (T : ℕ → Column) (k : ℕ) (X : ℤ) :=
  table (block (T k).z) (.const 0) (toneRate k) X 0

noncomputable section

def circle (k : ℕ) (o x : ℝ) : ℂ := Complex.exp (↑(angle k*(x-o))*Complex.I)

theorem spin (k : ℕ) (o : ℝ) : Spin (circle k o) (↑(angle k)*Complex.I) := by
  refine ⟨-(↑(angle k)*Complex.I*o),?_⟩
  funext x
  unfold circle
  congr 1
  push_cast
  ring

theorem re (k : ℕ) (o x : ℝ) : (circle k o x).re = cos (angle k*(x-o)) := by
  simp [circle,Complex.exp_re,Complex.mul_re,Complex.mul_im]

theorem im (k : ℕ) (o x : ℝ) : (circle k o x).im = sin (angle k*(x-o)) := by
  simp [circle,Complex.exp_im,Complex.mul_re,Complex.mul_im]

theorem bound (k : ℕ) (o x : ℝ) (_ : x ∈ Icc (0:ℝ) 1) : ‖circle k o x‖ ≤ 1 := by
  simp [circle,Complex.norm_exp,Complex.mul_re]

theorem exactTone (k : ℕ) : (toneRate k).Exact ((↑(angle k)*Complex.I)^2) := by
  rw [mul_pow,Complex.I_sq,mul_neg_one]
  refine ⟨by change (0:ℤ) < (Fden:ℤ)^2; decide,?_,?_⟩
  · rw [← Complex.ofReal_pow,Complex.neg_re,Complex.ofReal_re,angle_eq]
    simp only [toneRate,Int.cast_neg,Int.cast_pow,Int.cast_natCast,div_pow,neg_div]
  rw [← Complex.ofReal_pow,Complex.neg_im,Complex.ofReal_im]
  simp [toneRate]

variable {T : ℕ → Column} {k : ℕ} (a : ready T) (hk : k ≤ 40)
include a hk

theorem planar_under (X Y : ℤ) : (planarCode T k X Y).Under (planar (angle k) X Y) := by
  have v := table_ok X Y (spin k (1/2)) (bound k _) (exactTone k)
    (a.cosine hk) (a.sine hk)
  have f : ∀ j ≤ 200, Close (circle k (1/2) (tick j)).re (co k j) := by
    intro j h
    rw [re]
    exact (co_error hk h).trans (by norm_num [tol])
  have g : ∀ j ≤ 200, Close (circle k (1/2) (tick j)).im (si k j) := by
    intro j h
    rw [im]
    exact si_error hk h
  apply (v f (fun _ ↦ g)).weaken
  intro x _
  simp only [plane,re,im,planar,Harmonic.c,Harmonic.d,le_refl]

theorem axis_under (X : ℤ) : (axisCode T k X).Under (axial (angle k) X) := by
  have v := table_ok X 0 (spin k 0) (bound k _) (exactTone k) (a.score hk) (Word.rep_const 0)
  have f : ∀ j ≤ 200, Close (circle k 0 (tick j)).re (flat k j) := by
    intro j h
    rw [re,sub_zero]
    exact (flat_error hk h).trans (by norm_num [tol])
  have g : ¬((0:ℤ) ≠ 0 ∨ (toneRate k).cy X 0 ≠ 0) := by simp [Rate.cy,toneRate]
  apply (v f (fun e ↦ (g e).elim)).weaken
  intro x _
  simp only [plane,re,sub_zero,Int.cast_zero,zero_mul,add_zero,axial,score,le_refl]

theorem modes (m : Mode) (e : m.s.k=k) :
    (planarCode T m.s.k (-m.x) (-m.y)).Under (fun x ↦ -m.primary x) ∧
    (axisCode T m.s.k (-m.c)).Under (fun x ↦ -m.secondary x) := by
  subst k
  constructor
  · apply (planar_under a hk (-m.x) (-m.y)).weaken
    intro x _
    simp only [Mode.primary,planar,Int.cast_neg,neg_mul,neg_add,le_refl]
  apply (axis_under a hk (-m.c)).weaken
  intro x _
  simp only [Mode.secondary,axial,Int.cast_neg,neg_mul,le_refl]

end
end Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Branches.Trees.Turn.Spline
#check @modes
#print axioms planar_under
#print axioms axis_under
#print axioms modes
