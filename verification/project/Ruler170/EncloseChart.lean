module

public import Ruler170.EncloseHorner

/-!
# Change of coordinates on a normalized panel

All locations are in units of 10 to the power minus 45. A terminal
panel includes its right-hand endpoint.
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

noncomputable section

def edge (n : ℕ) := (n:ℝ)/(B:ℝ)
def hull (u : Panel) := Icc (edge u.l) (edge u.r)
def domain (u : Panel) :=
  if u.r = B then hull u else Ico (edge u.l) (edge u.r)
def arg (u : Panel) (x : ℝ) :=
  (2*(B:ℝ)*x - ((u.l:ℝ)+u.r)) / ((u.r:ℝ)-u.l)
def height (u : Panel) (x : ℝ) := eval (scaled u.z) (arg u x) / D

theorem base_pos : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by decide +kernel)

theorem edge_le {l r : ℕ} : edge l ≤ edge r ↔ l ≤ r := by
  rw [edge,edge,div_le_div_iff_of_pos_right base_pos,Nat.cast_le]

theorem edge_lt {l r : ℕ} : edge l < edge r ↔ l < r := by
  rw [edge,edge,div_lt_div_iff_of_pos_right base_pos,Nat.cast_lt]

theorem edge_end : edge B = 1 := div_self base_pos.ne'

theorem valid (u : Panel) (h : u.valid = true) : u.l < u.r :=
  (of_decide_eq_true h).1

theorem row_eval (s : List ℤ) (x : ℝ) :
    (row s).val x = eval s x / D := by
  induction s with
  | nil => simp only [eval,zero_div]; rfl
  | cons a t ih =>
    change ((a/D:ℚ):ℝ) + x * (row t).val x = _
    rw [eval,ih,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
    ring

theorem arg_eq (u : Panel) (x : ℝ) (h : u.valid = true) :
    2/(edge u.r-edge u.l)*x + -(edge u.l+edge u.r)/(edge u.r-edge u.l) = arg u x := by
  have P := base_pos
  have I : 0 < (u.r:ℝ)-u.l := sub_pos.mpr (by exact_mod_cast valid u h)
  simp only [edge,arg,← sub_div,← add_div]
  field_simp
  ring

theorem single (u : Panel) (x : ℝ) (h : u.valid = true) :
    u.poly.val x = (domain u).indicator (height u) x := by
  rw [Panel.poly,val_segment (div_le_div_of_nonneg_right
    (by exact_mod_cast (valid u h).le) Bpos.le)]
  simp only [Rat.cast_div,Rat.cast_natCast,decide_eq_true_eq]
  have F : ((row (scaled u.z)).translate (u.l/B) (u.r/B)).val = height u := by
    funext y
    rw [Poly.translate_val,row_eval,height]
    simp only [Rat.cast_div,Rat.cast_natCast]
    rw [← arg_eq u y h]
    rfl
  rw [F]
  rfl

end

end Ruler170.Enclose
#print axioms Ruler170.Enclose.single
