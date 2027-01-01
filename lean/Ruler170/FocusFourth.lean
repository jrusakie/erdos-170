module

public import Ruler170.FocusConvex

/-! Resto unilateral de cuarto orden de la cúbica equiespaciada
y norma de su operador de interpolación sobre las cuatro muestras. -/

@[expose] public section
open Real Set
namespace Ruler170.Focus
open Ruler170.Branches.Trees.Turn.Spline
noncomputable section

variable {f g m : ℝ → ℝ} {a h u v M : ℝ}

private theorem uplift (p : Twice f g) (a M : ℝ) :
    Twice (fun t ↦ f t+(M/24)*(t-a)^4) (fun t ↦ g t+(M/2)*(t-a)^2) := by
  obtain ⟨d,k,l⟩ := p
  have t (x : ℝ) := (hasDerivAt_id' x).sub_const a
  refine ⟨fun x ↦ d x+(M/6)*(x-a)^3,fun x ↦ ?_,fun x ↦ ?_⟩
  · convert (k x).add (((t x).pow 4).const_mul (M/24)) using 1
    norm_num
    ring
  · convert (l x).add (((t x).pow 3).const_mul (M/6)) using 1
    norm_num
    ring

private theorem shifted (p : Twice g m) (a M : ℝ) :
    Twice (fun t ↦ g t+(M/2)*(t-a)^2) (fun t ↦ m t+M) := by
  obtain ⟨d,k,l⟩ := p
  have t (x : ℝ) := (hasDerivAt_id' x).sub_const a
  refine ⟨fun x ↦ d x+M*(x-a),fun x ↦ ?_,fun x ↦ ?_⟩
  · convert (k x).add (((t x).pow 2).const_mul (M/2)) using 1
    norm_num
    ring
  · convert (l x).add ((t x).const_mul M) using 1
    ring

theorem product_cap (u v : ℝ) (s : u+v=1) : u*v ≤ 1/4 := by
  nlinarith only [sq_nonneg (u-v),congrArg (fun x : ℝ ↦ x^2) s]

theorem ink_fourth (p : Twice f g) (q : Twice g m) (c : ∀ t, -M ≤ m t) (hM : 0 ≤ M)
    (hp : 0 < h) (hu : 0 ≤ u) (hv : 0 ≤ v) (e : u+v=1) :
    ink (f (a-h)) (f a) (f (a+h)) (f (a+2*h)) u v ≤ f (a+v*h)+3/128*M*h^4 := by
  have z := ink_le (a := a) (uplift p a M) (shifted q a M)
    (fun t ↦ by linarith only [c t]) hp hu hv e
  have t := product_cap u v e
  have k : u*v*(2+u*v) ≤ 9/16 := by
    have r := mul_le_mul t (show 2+u*v ≤ 9/4 by linarith only [t])
      (by positivity) (by norm_num)
    linarith only [r]
  unfold ink at z ⊢
  rw [show u=1-v by linarith only [e]] at z k ⊢
  linear_combination z + (M*h^4/24)*k

theorem ink_nodes {l i j r L I J R ε : ℝ}
    (b₁ : L-l ≤ ε) (b₂ : i-I ≤ ε) (b₃ : j-J ≤ ε) (b₄ : R-r ≤ ε)
    (hn : 0 ≤ ε) (hu : 0 ≤ u) (hv : 0 ≤ v) (s : u+v=1) :
    ink l i j r u v ≤ ink L I J R u v + 5/4*ε := by
  have t := product_cap u v s
  have e := show u=1-v by linarith only [s]
  have p := mul_le_mul_of_nonneg_left b₁ (show 0 ≤ u*v*(1+u)/6 by positivity)
  have q := mul_le_mul_of_nonneg_left b₂ (show 0 ≤ u*(1+u*v/2) by positivity)
  have y := mul_le_mul_of_nonneg_left b₃ (show 0 ≤ v*(1+u*v/2) by positivity)
  have z := mul_le_mul_of_nonneg_left b₄ (show 0 ≤ u*v*(1+v)/6 by positivity)
  unfold ink
  rw [e] at p q y z t ⊢
  linear_combination p+q+y+z+ε*t

end
end Ruler170.Focus
open Ruler170.Focus
#check @ink_fourth
#print axioms ink_fourth
#print axioms ink_nodes
