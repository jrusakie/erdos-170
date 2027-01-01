module

public import Ruler170.EncloseRanges

/-!
# Endpoints and the two small intervals at the left cut
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

theorem h_near (x : ℝ) (e : x ∈ Icc b₀ 0.160297) : |seed.val x| ≤ 0.000307 := by
  have E : edge rightK = 0.160297 := by norm_num [edge,rightK,B]
  have H := from_box (Data.cert forward_ok hcut x ⟨e.1,e.2.trans (by norm_num)⟩
    (by rwa [knot_eq,E]))
  rw [← seed_eq]
  norm_num at H
  exact abs_le.mpr ⟨by linarith only [H.1],by linarith only [H.2]⟩

theorem tip_eq : edge tipK = b₀ + 0.000001 := by
  have E (k n : ℕ) : edge (k+n) = edge k + edge n := by
    simp only [edge,Nat.cast_add,add_div]
  exact (E knot (10^39)).trans (congrArg₂ (· + ·) knot_eq
    (by norm_num [edge,B] : edge (10^39) = 0.000001))

theorem h_tip (x : ℝ) (e : x ∈ Icc b₀ (b₀+0.000001)) : |seed.val x| ≤ 0.000004 := by
  have E := tip_eq
  have H := from_box (Data.cert forward_ok htip x ⟨e.1,e.2.trans (by norm_num [b₀])⟩
    (by rwa [knot_eq,E]))
  rw [← seed_eq]
  norm_num at H
  exact abs_le.mpr ⟨by linarith only [H.1],by linarith only [H.2]⟩

theorem p_near (x : ℝ) (e : x ∈ Icc b₀ 0.160297) : 5.28 ≤ slope.val x := by
  have E : edge rightK = 0.160297 := by norm_num [edge,rightK,B]
  have H := from_box (Data.cert slope_ok pcut x ⟨e.1,e.2.trans (by norm_num)⟩
    (by rwa [knot_eq,E]))
  norm_num at H
  linarith only [H.1]

def atLeft : List ℤ → ℤ
  | [] => 0
  | a::v => a - atLeft v

def zeroValue (f : Data) : ℚ :=
  match f.rows with
  | [] => 0
  | u::_ => atLeft (scaled u.z) / (f.denom : ℚ)

theorem atLeft_eval (s : List ℤ) : eval s (-1) = atLeft s := by
  induction s with
  | nil => simp [eval,atLeft]
  | cons a t ih => rw [eval,ih,atLeft,Int.cast_sub]; ring

theorem arg_zero (u : Panel) (h : u.valid = true) : arg u (edge u.l) = -1 := by
  have P := base_pos
  have N : 0 < (u.r:ℝ)-u.l := sub_pos.mpr (by exact_mod_cast valid u h)
  rw [arg,edge,div_eq_iff N.ne']
  field_simp
  ring

end Ruler170.Enclose
#print axioms Ruler170.Enclose.h_near
