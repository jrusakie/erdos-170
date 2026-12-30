module

public import Ruler170.ExactWeights

/-!
# Combining the normalized panels

For the two panels at the right a constant replaces the normalized row.
The endpoint convention is encoded in the resulting jump list.
-/

@[expose] public section
open MeasureTheory
namespace Ruler170.Exact.Short
open PolynomialTrial Stationary

structure Panel where
  l : ℕ
  r : ℕ
  z : List ℤ

def Panel.valid (u : Panel) := decide (u.l < u.r ∧ u.z.length ≤ 28)

def Panel.numerator (u : Panel) : ℤ := (u.r-u.l:ℤ) * moment 0 (scaled u.z)

def Panel.poly (u : Panel) : Curve :=
  let l := (u.l:ℚ)/B
  let r := (u.r:ℚ)/B
  segment l r (decide (u.r = B)) ((row (scaled u.z)).translate l r)

def denominator : ℕ := 2*B*D*W

def numerator (t : List Panel) := (t.map Panel.numerator).sum

def total (t : List Panel) : ℚ := aRef + (numerator t:ℚ) / denominator

def curve (t : List Panel) : Curve := (Curve.pack (t.flatMap Panel.poly)).reverse

theorem Bpos : (0:ℚ) < B := by exact_mod_cast (show 0 < B by decide +kernel)

theorem Panel.evaluate (u : Panel) (ok : u.valid = true) :
    Integrable u.poly.val ∧ (∫ x, u.poly.val x) =
      (((u.numerator:ℚ)/denominator : ℚ):ℝ) := by
  obtain ⟨hl,hd⟩ := of_decide_eq_true ok
  have I : (u.l:ℚ)/B < (u.r:ℚ)/B := div_lt_div_of_pos_right (by exact_mod_cast hl) Bpos
  have H := Poly.segment_integral (row (scaled u.z)) I (decide (u.r = B))
  refine ⟨H.1,H.2.trans ?_⟩
  apply congrArg (fun z : ℚ ↦ (z:ℝ))
  rw [area u.z hd,Panel.numerator,denominator]
  push_cast
  ring

theorem evaluate (t : List Panel) (ok : t.all Panel.valid = true) :
    let f := Curve.val (t.flatMap Panel.poly)
    Integrable f ∧ (∫ x, f x) = (((numerator t:ℚ)/denominator : ℚ):ℝ) := by
  dsimp only
  induction t with
  | nil => simp [numerator,show Curve.val [] = (fun _ ↦ 0) from funext Curve.val_nil]
  | cons u t ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨hu,U⟩ := u.evaluate ok.1
    obtain ⟨ht,V⟩ := ih ok.2
    rw [List.flatMap_cons,funext (Curve.val_add u.poly (t.flatMap Panel.poly))]
    refine ⟨hu.add ht,?_⟩
    rw [integral_add hu ht,U,V]
    simp only [numerator,List.map_cons,List.sum_cons,Int.cast_add,add_div,Rat.cast_add]

theorem sum_eq (t : List Panel) (ok : t.all Panel.valid = true) :
    (total t:ℝ) = mass a₀ (curve t).val := by
  have H : (curve t).val = Curve.val (t.flatMap Panel.poly) := by
    funext x
    unfold curve Curve.val
    rw [List.map_reverse,List.sum_reverse]
    exact Curve.val_pack _ _
  rw [H,mass,(evaluate t ok).2,total,Rat.cast_add,cast_a]

end Ruler170.Exact.Short
#print axioms Ruler170.Exact.Short.sum_eq
