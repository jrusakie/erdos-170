module

public import Ruler170.SplineRound

/-! Minorante simultáneo para una tabla del exponencial complejo. -/

@[expose] public section
open Real Set
namespace Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Borel CosInt Ruler170.Harmonic.Laplace

def fee (X Y : ℤ) := (|X|+|Y|)* (2*tol:ℤ)

def mix (p q : Word) (X Y : ℤ) := (p.scale X).add (q.scale Y)

def table (p q : Word) (r : Rate) (X Y : ℤ) : Track :=
  let U := r.cx X Y
  let V := r.cy X Y
  .smooth ((mix p q X Y).sub (.const (fee X Y)))
    ((mix p q U V).add (.const (fee U V + (S:ℤ)*r.extra X Y)))

noncomputable section

def Close (z : ℝ) (i : ℤ) := |(i:ℝ) - (S:ℝ)*z| ≤ 2*(tol:ℝ)

theorem weight {z : ℝ} {a : ℤ} (X : ℤ) (p : X ≠ 0 → Close z a) :
    |(X:ℝ)*(a:ℝ)-(S:ℝ)*((X:ℝ)*z)| ≤ |(X:ℝ)| *(2*(tol:ℝ)) := by
  by_cases e : X = 0
  · simp [e]
  rw [show (X:ℝ)*(a:ℝ)-(S:ℝ)*((X:ℝ)*z)=(X:ℝ)*(a-S*z) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_left (p e) (abs_nonneg _)

theorem project {z : ℂ} {a b : ℤ} (X Y : ℤ) (p : Close z.re a)
    (q : Y ≠ 0 → Close z.im b) :
    |((X*a+Y*b:ℤ):ℝ)-(S:ℝ)*plane X Y z| ≤ (fee X Y:ℝ) := by
  have t := (abs_add_le _ _).trans (add_le_add (weight X (fun _ ↦ p)) (weight Y q))
  unfold plane fee
  push_cast
  convert t using 1
  · congr 1; ring
  ring

theorem table_ok {p q : Word} {z : ℝ → ℂ} {r : Rate} {w : ℂ} (X Y : ℤ)
    (h : Spin z w) (b : ∀ x ∈ Icc (0:ℝ) 1, ‖z x‖ ≤ 1) (e : r.Exact (w^2))
    {m n : ℕ → ℤ} (u : p.Rep m) (v : q.Rep n)
    (hx : ∀ j ≤ 200, Close (z (tick j)).re (m j))
    (hy : Y ≠ 0 ∨ r.cy X Y ≠ 0 → ∀ j ≤ 200, Close (z (tick j)).im (n j)) :
    (table p q r X Y).Under (fun x ↦ plane X Y (z x)) := by
  let U := r.cx X Y
  let V := r.cy X Y
  have bn (j : ℕ) (hj : j ≤ 200) : ‖z (tick j)‖ ≤ 1 :=
    b _ ⟨by unfold tick; positivity,(div_le_one (by norm_num : (0:ℝ)<200)).mpr
      (by exact_mod_cast hj)⟩
  apply Track.of_nodes (h.first X Y) (h.second X Y) (fun x hx ↦ fourth_bound X Y (w^2) (b x hx))
    (by positivity) (((u.scale X).add (v.scale Y)).sub (Word.rep_const (fee X Y)))
    (((u.scale U).add (v.scale V)).add (Word.rep_const (fee U V+(S:ℤ)*r.extra X Y)))
  · intro j hj
    have d := (abs_le.mp (project (z := z (tick j)) X Y (hx j hj)
      (fun a ↦ hy (.inl a) j hj))).2
    rw [Int.cast_sub]
    linarith only [d]
  intro j hj
  have d := (abs_le.mp (project (z := z (tick j)) U V (hx j hj)
    (fun a ↦ hy (.inr a) j hj))).1
  have s := mul_le_mul_of_nonneg_left (e.upper X Y _ (bn j hj)) pos.le
  rw [Int.cast_add,Int.cast_add (fee U V),Int.cast_mul (S:ℤ),Int.cast_natCast]
  change _ ≤ (S:ℝ)*(plane U V _ + _) at s
  linarith only [d,s]

end
end Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Branches.Trees.Turn.Spline
#check @table_ok
#print axioms table_ok
