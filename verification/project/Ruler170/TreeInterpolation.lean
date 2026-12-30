module

public import Ruler170.TreeAbsorb
public import Mathlib.Analysis.Convex.Deriv

/-!
# Lower bounds between consecutive samples

A one-sided interpolation error adds under sums. For a cosine with
a signed amplitude the concave function is c cos x − |c| x²/2.
-/

@[expose] public section
open Real Set
noncomputable section

namespace Ruler170.Branches.Trees

def Bend (f : ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ a b u v : ℝ, 0 ≤ u → 0 ≤ v → u+v = 1 →
    u * f a + v * f b ≤ f (u*a+v*b) + M * (b-a)^2 / 8

namespace Bend

variable {f g : ℝ → ℝ} {M N : ℝ}

theorem const (c : ℝ) : Bend (fun _ ↦ c) 0 := by
  intro _ _ u v _ _ h
  rw [← add_mul,h,one_mul,zero_mul,zero_div,add_zero]

theorem add (hf : Bend f M) (hg : Bend g N) :
    Bend (fun x ↦ f x + g x) (M+N) := by
  intro a b u v hu hv h
  linear_combination hf a b u v hu hv h + hg a b u v hu hv h

theorem mono (hf : Bend f M) (h : M ≤ N) : Bend f N := by
  intro a b u v hu hv hvu
  exact (hf a b u v hu hv hvu).trans (by gcongr)

private theorem concave (c : ℝ) :
    ConcaveOn ℝ univ (fun x : ℝ ↦ c * cos x - |c| / 2 * x^2) := by
  have d (x : ℝ) : HasDerivAt (fun y ↦ c * cos y - |c| / 2 * y^2)
      (c * -sin x - |c| * x) x := by
    convert ((hasDerivAt_cos x).const_mul c).sub
      (((hasDerivAt_id' x).pow 2).const_mul (|c| / 2)) using 1
    norm_num
    ring
  have e (x : ℝ) : HasDerivAt (fun y ↦ c * -sin y - |c| * y)
      (c * -cos x - |c|) x := by
    simpa only [mul_one] using! (((hasDerivAt_sin x).neg.const_mul c).sub
      ((hasDerivAt_id' x).const_mul |c|))
  have D := funext (fun x ↦ (d x).deriv)
  apply concaveOn_of_deriv2_nonpos' convex_univ
  · exact fun x _ ↦ (d x).differentiableAt.differentiableWithinAt
  · rw [D]
    exact fun x _ ↦ (e x).differentiableAt.differentiableWithinAt
  intro x _
  change deriv (deriv _) x ≤ _
  rw [D,(e x).deriv]
  apply sub_nonpos.mpr
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_neg]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one x)

theorem cosine (c : ℝ) : Bend (fun x ↦ c * cos x) |c| := by
  intro a b u v hu hv h
  have w := (concave c).2 (mem_univ a) (mem_univ b) hu hv h
  simp only [smul_eq_mul] at w
  have z : u = 1-v := by linarith
  subst u
  linear_combination w + |c| * (b-a)^2 / 8 * sq_nonneg (2*v-1)

theorem affine (hf : Bend f M) (ω e δ : ℝ) :
    Bend (fun x ↦ f (ω*(x-e)+δ)) (M*ω^2) := by
  intro a b u v hu hv h
  have w := hf (ω*(a-e)+δ) (ω*(b-e)+δ) u v hu hv h
  rw [show u*(ω*(a-e)+δ)+v*(ω*(b-e)+δ) = ω*(u*a+v*b-e)+δ by
    linear_combination (δ-ω*e)*h] at w
  convert w using 1
  ring

theorem centered (c ω : ℝ) :
    Bend (fun x ↦ c * cos (ω*(x-1/2))) (|c| * ω^2) := by
  simpa only [add_zero] using (cosine c).affine ω (1/2) 0

theorem lower (hf : Bend f M) {a b x l : ℝ} (hx : x ∈ Icc a b)
    (ha : l + M*(b-a)^2/8 ≤ f a) (hb : l + M*(b-a)^2/8 ≤ f b) :
    l ≤ f x := by
  rcases (hx.1.trans hx.2).eq_or_lt with h|h
  · have := le_antisymm hx.2 (h ▸ hx.1 : b ≤ x)
    subst x
    subst a
    simpa using ha
  have d := sub_pos.mpr h
  let v := (x-a)/(b-a)
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hx.1) d.le
  have hu : 0 ≤ 1-v := sub_nonneg.mpr ((div_le_one d).mpr (by linarith [hx.2]))
  have w := hf a b (1-v) v hu hv (by ring)
  rw [show (1-v)*a + v*b = x by unfold v; field_simp; ring] at w
  linear_combination w + (1-v)*ha + v*hb

end Bend
end Ruler170.Branches.Trees

open Ruler170.Branches.Trees
#check @Bend.centered
#check @Bend.lower
#print axioms Bend.centered
#print axioms Bend.lower
