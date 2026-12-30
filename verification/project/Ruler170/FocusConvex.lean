module

public import Ruler170.FocusInspect
public import Ruler170.SplineCurve

/-! Una cuarta derivada no negativa hace que el interpolante cardinal
quede por debajo en el intervalo central. No se suponen derivadas acotadas
fuera de los cuatro nodos salvo la condición de signo. -/

@[expose] public section
open Real Set
namespace Ruler170.Focus
open Ruler170.Branches.Trees.Turn.Spline
noncomputable section

variable {f g m : ℝ → ℝ} {a h u v : ℝ}

theorem centered (p : Twice f g) (c : ∀ t, 0 ≤ g t) (x y : ℝ) :
    2*f x ≤ f (x+y)+f (x-y) := by
  have E {a b : ℝ} (t : a < b) : 2*f ((a+b)/2) ≤ f a + f b := by
    have d := p.neg.cap (A := 0) (B := 0) (u := 1/2) (v := 1/2) t
      (fun r s _ _ _ ↦ by simpa only [mul_zero,add_zero] using neg_nonpos.mpr (c (r*a+s*b)))
      (by norm_num) (by norm_num) (by norm_num)
    rw [show (1:ℝ)/2*a+1/2*b=(a+b)/2 by ring] at d
    linarith only [d]
  rcases lt_trichotomy (x+y) (x-y) with e|e|e
  · simpa only [show (x+y+(x-y))/2=x by ring] using E e
  · rw [show y=0 by linarith only [e],add_zero,sub_zero,two_mul]
  · have d := E e
    rw [show (x-y+(x+y))/2=x by ring] at d
    linarith only [d]

theorem symmetric (p : Twice f g) (x : ℝ) :
    Twice (fun t ↦ f (x+t)+f (x-t)-g x*t^2)
      (fun t ↦ g (x+t)+g (x-t)-2*g x) := by
  obtain ⟨d,k,l⟩ := p
  have plus (t : ℝ) : HasDerivAt (fun z ↦ x+z) 1 t := (hasDerivAt_id' t).const_add x
  have sub (t : ℝ) : HasDerivAt (fun z ↦ x-z) (-1) t := (hasDerivAt_id' t).const_sub x
  refine ⟨fun t ↦ d (x+t)-d (x-t)-2*g x*t,fun t ↦ ?_,fun t ↦ ?_⟩
  · convert (((k _).comp t (plus t)).add ((k _).comp t (sub t))).sub
      (((hasDerivAt_id' t).pow 2).const_mul (g x)) using 1
    · rfl
    norm_num
    ring
  · convert (((l _).comp t (plus t)).sub ((l _).comp t (sub t))).sub
      ((hasDerivAt_id' t).const_mul (2*g x)) using 1
    · rfl
    ring

theorem central_bound (p : Twice f g) (q : Twice g m) (c : ∀ t, 0 ≤ m t) (x y : ℝ) :
    g x * y^2 ≤ f (x-y)+f (x+y)-2*f x := by
  have z := centered (symmetric p x) (fun t ↦ sub_nonneg.mpr (centered q c x t)) 0 y
  simp only [zero_add,zero_sub,add_zero,sub_zero,← sub_eq_add_neg,sub_neg_eq_add,neg_sq] at z
  linarith only [z]

theorem ink_le (p : Twice f g) (q : Twice g m) (c : ∀ t, 0 ≤ m t) (hp : 0 < h)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (e : u+v=1) :
    ink (f (a-h)) (f a) (f (a+h)) (f (a+2*h)) u v ≤ f (a+v*h) := by
  have b := p.cubic q (M := 0) (show a < a+h by linarith only [hp])
    (fun x _ ↦ by simpa only [neg_zero] using c x) le_rfl hu hv e
  rw [show u*a+v*(a+h)=a+v*h by linear_combination a*e,add_sub_cancel_left] at b
  have d := central_bound p q c a h
  have k := central_bound p q c (a+h) h
  rw [add_sub_cancel_right,show a+h+h=a+2*h by ring] at k
  unfold ink
  linear_combination b + (u*v*(1+u)/6)*d + (u*v*(1+v)/6)*k

end
end Ruler170.Focus
open Ruler170.Focus
#print axioms ink_le
