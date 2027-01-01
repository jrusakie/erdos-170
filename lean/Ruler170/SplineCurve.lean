module

public import Ruler170.LaplaceHalf

/-! Minorante cúbico a partir de dos curvaturas y de un resto de cuarto orden. -/

@[expose] public section
open Real Set
namespace Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Borel CosInt Ruler170.Harmonic.Laplace

noncomputable section

def Twice (f g : ℝ → ℝ) : Prop :=
  ∃ d : ℝ → ℝ, (∀ x, HasDerivAt f (d x) x) ∧ (∀ x, HasDerivAt d (g x) x)

variable {f g m : ℝ → ℝ} {a b u v A B M : ℝ}

theorem Twice.neg (p : Twice f g) : Twice (fun x ↦ -f x) (fun x ↦ -g x) := by
  obtain ⟨d,h,k⟩ := p
  exact ⟨fun x ↦ -d x,fun x ↦ (h x).neg,fun x ↦ (k x).neg⟩

private theorem concave_sub (p : Twice f g) (C : ℝ)
    (h : ∀ x ∈ Icc a b, g x ≤ A + C*(x-a)) :
    ConcaveOn ℝ (Icc a b) (fun x ↦ f x - (A/2*(x-a)^2+C/6*(x-a)^3)) := by
  obtain ⟨d,hf,hg⟩ := p
  have t (x : ℝ) := (hasDerivAt_id' x).sub_const a
  have d₁ (x : ℝ) : HasDerivAt (fun y ↦ f y - (A/2*(y-a)^2+C/6*(y-a)^3))
      (d x - (A*(x-a)+C/2*(x-a)^2)) x := by
    convert (hf x).sub ((((t x).pow 2).const_mul (A/2)).add
      (((t x).pow 3).const_mul (C/6))) using 1
    norm_num
    ring
  have d₂ (x : ℝ) : HasDerivAt (fun y ↦ d y - (A*(y-a)+C/2*(y-a)^2))
      (g x - (A+C*(x-a))) x := by
    convert (hg x).sub (((t x).const_mul A).add (((t x).pow 2).const_mul (C/2))) using 1
    norm_num
    ring
  have eq := funext (fun x ↦ (d₁ x).deriv)
  apply concaveOn_of_deriv2_nonpos' (convex_Icc a b)
  · exact fun x _ ↦ (d₁ x).differentiableAt.differentiableWithinAt
  · rw [eq]
    exact fun x _ ↦ (d₂ x).differentiableAt.differentiableWithinAt
  intro x hx
  change deriv (deriv _) x ≤ _
  rw [eq,(d₂ x).deriv]
  exact sub_nonpos.mpr (h x hx)

theorem Twice.cap (p : Twice f g) (ab : a < b)
    (h : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r+s=1 → g (r*a+s*b) ≤ r*A+s*B)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (e : u+v=1) :
    u*f a+v*f b ≤ f (u*a+v*b) +
      u*v*((1+u)*(A*(b-a)^2/6)+(1+v)*(B*(b-a)^2/6)) := by
  let C := (B-A)/(b-a)
  have he : C*(b-a) = B-A := div_mul_cancel₀ _ (sub_pos.mpr ab).ne'
  have bound (x : ℝ) (hx : x ∈ Icc a b) : g x ≤ A+C*(x-a) := by
    let s := (x-a)/(b-a)
    have k : s*(b-a)=x-a := div_mul_cancel₀ _ (sub_pos.mpr ab).ne'
    have i : 0 ≤ s := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr ab).le
    have j : 0 ≤ 1-s := sub_nonneg.mpr ((div_le_one (sub_pos.mpr ab)).mpr
      (by linarith only [hx.2]))
    have y := h (1-s) s j i (by ring)
    rw [show (1-s)*a+s*b=x by linear_combination k] at y
    linear_combination y - s*he + C*k
  have z := (concave_sub p C bound).2 (left_mem_Icc.mpr ab.le)
    (right_mem_Icc.mpr ab.le) hu hv e
  simp only [smul_eq_mul] at z
  have eu : u = 1-v := by linarith only [e]
  subst u
  rw [show B = A+C*(b-a) by linarith only [he]]
  linear_combination z

theorem Twice.cubic (p : Twice f g) (q : Twice g m) (ab : a < b)
    (h : ∀ x ∈ Icc a b, -M ≤ m x) (hM : 0 ≤ M)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (e : u+v=1) :
    u*f a+v*f b ≤ f (u*a+v*b) + u*v*
      ((1+u)*(g a*(b-a)^2/6 + M*(b-a)^4/48) +
       (1+v)*(g b*(b-a)^2/6 + M*(b-a)^4/48)) := by
  let E := M*(b-a)^2/8
  have bound (r s : ℝ) (i : 0 ≤ r) (j : 0 ≤ s) (k : r+s=1) :
      g (r*a+s*b) ≤ r*(g a+E)+s*(g b+E) := by
    have w : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y=1 →
        -m (x*a+y*b) ≤ x*M+y*M := by
      intro x y hx hy e'
      rw [← add_mul,e',one_mul]
      have t : x*a+y*b ∈ Icc a b :=
        (convex_Icc a b) (left_mem_Icc.mpr ab.le) (right_mem_Icc.mpr ab.le) hx hy e'
      exact neg_le.mpr (h _ t)
    have r₁ := q.neg.cap ab w i j k
    have uv : r*s ≤ 1/4 := by nlinarith only [sq_nonneg (r-s),congrArg (fun x : ℝ ↦ x^2) k]
    have ec : 0 ≤ M*(b-a)^2/2 := by positivity
    unfold E
    linear_combination r₁ + (M*(b-a)^2/2)*uv - (M*(b-a)^2/8-M*(b-a)^2*r*s/6)*k
  simpa only [E,add_mul,add_div,show M*(b-a)^2/8*(b-a)^2/6 = M*(b-a)^4/48 by ring]
    using p.cap ab bound hu hv e

end
end Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Branches.Trees.Turn.Spline
#check @Twice.cubic
#print axioms Twice.cap
#print axioms Twice.cubic
