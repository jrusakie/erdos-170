module

public import Ruler170.BarrierSign

/-!
# Clearing the denominators of the two squared residuals

The slope panel here already includes the normalization in Enclose.slope.
The integer reserve pays for replacing the two fixed profiles by the
actual solution. The prime is in the physical, not local, coordinate.
-/

@[expose] public section
open Real Set
namespace Ruler170.Barrier
open Ruler170.Enclose Ruler170.Exact.Short

def scale : ℤ := 10^24
def den : ℤ := 621922*1000000*forward.denom*slope.denom
def length (u : Panel) : ℤ := (u.r:ℤ)-u.l

def profile (u v : Panel) (r : ℤ) :=
  add (mul (621922*1000000*slope.denom) (scaled u.z))
    (mul (621922*r*forward.denom) (scaled v.z))

def other (p : List ℤ) := add p [-(1000000^2*forward.denom*slope.denom)]

def remainder (u : Panel) (q p : List ℤ) :=
  add (mul (400*B*den^2:ℤ) (step q))
    (add (mul (800*length u*den^2) q)
      (add (mul (-11*length u*scale) (times p p)) [-11*length u*10^12*den^2]))

def checks (u v : Panel) (r i j : ℤ) (q : List ℤ) :=
  let p := profile u v r
  positive i j (remainder u q p) && positive i j (remainder u q (other p))

noncomputable section

def ratio (r : ℤ) : ℝ := r / 1000000
def rate (u : Panel) : ℝ := 2*(B:ℝ)/(length u:ℝ)
def bill (u : Panel) (q : List ℤ) (x : ℝ) :=
  (rate u*eval (step q) x + 4*eval q x)/(scale:ℝ)

theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale]

theorem length_pos {u : Panel} (v : u.valid = true) : 0 < (length u:ℝ) := by
  rw [length,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  exact sub_pos.mpr (by exact_mod_cast valid u v)

theorem den_pos : 0 < (den:ℝ) := by
  have P := Data.denom_pos forward_ok
  have Q := Data.denom_pos slope_ok
  rw [den,Int.cast_mul,Int.cast_mul,Int.cast_mul,Int.cast_ofNat,Int.cast_ofNat]
  positivity

theorem panel_value {f : Data} (h : f.valid = true) {u : Panel} (m : u ∈ f.rows)
    {t : ℝ} (e : t ∈ domain u) : f.val t = eval (scaled u.z) (arg u t) / f.denom := by
  rw [Data.val,Chain.value (Data.ok h) m e,height,div_div,Data.denom,
    Int.cast_mul,Int.cast_natCast,Int.cast_natCast]

theorem profile_eval {u v : Panel} (m : u ∈ forward.rows) (n : v ∈ slope.rows)
    (l : u.l = v.l) (a : u.r = v.r) (r : ℤ) {t : ℝ} (e : t ∈ domain u) :
    eval (profile u v r) (arg u t) / (den:ℝ) = forward.val t + ratio r*slope.val t := by
  have d : t ∈ domain v := by simpa only [domain,hull,l,a] using e
  have y : arg v t = arg u t := by rw [arg,arg,l,a]
  have P := Data.denom_pos forward_ok
  have Q := Data.denom_pos slope_ok
  rw [panel_value forward_ok m e,panel_value slope_ok n d,y]
  simp only [profile,eval_add,eval_mul,den,ratio,Int.cast_mul,Int.cast_ofNat]
  field_simp

theorem other_eval (p : List ℤ) (x : ℝ) :
    eval (other p) x / (den:ℝ) = eval p x / (den:ℝ) - 1/0.621922 := by
  have P := Data.denom_pos forward_ok
  have Q := Data.denom_pos slope_ok
  simp only [other,eval_add,eval,den,Int.cast_neg,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  field_simp
  ring

private theorem scale_ineq (d l b P Q Q' : ℝ) (hd : 0 < d) (hl : 0 < l)
    (h : 0 ≤ 400*b*d^2*Q' + (800*l*d^2*Q +
      (-11*l*10^24*(P*P)+ -11*l*10^12*d^2))) :
    0.055*((P/d)^2 + 1e-12) ≤ (2*b/l*Q' + 4*Q)/10^24 := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 200*l*d^2*10^24 by positivity)
  field_simp
  linarith only [h]

theorem remainder_ok {u : Panel} (h : u.valid = true) {p q : List ℤ} {x : ℝ}
    (e : 0 ≤ eval (remainder u q p) x) :
    0.055*((eval p x / (den:ℝ))^2 + 1e-12) ≤ bill u q x := by
  simp only [remainder,eval_add,eval_mul,eval_times,eval,scale,Int.cast_mul,Int.cast_natCast,
    Int.cast_neg,Int.cast_pow,Int.cast_ofNat,mul_zero,add_zero] at e
  rw [bill,rate,scale,Int.cast_pow,Int.cast_ofNat]
  exact scale_ineq _ _ _ _ _ _ den_pos (length_pos h) e

theorem checks_ok {u v : Panel} (h : u.valid = true) (m : u ∈ forward.rows)
    (n : v ∈ slope.rows) (l : u.l = v.l) (a : u.r = v.r)
    {r i j : ℤ} {q : List ℤ} (hc : checks u v r i j q = true)
    {t : ℝ} (e : t ∈ domain u) (z : arg u t ∈ Icc (coord i) (coord j)) :
    let X := forward.val t + ratio r*slope.val t
    0.055*(X^2 + 1e-12) ≤ bill u q (arg u t) ∧
    0.055*((1/0.621922-X)^2 + 1e-12) ≤ bill u q (arg u t) := by
  simp only [checks,Bool.and_eq_true] at hc
  obtain ⟨U,V⟩ := hc
  have A := remainder_ok h (positive_ok U z)
  have C := remainder_ok h (positive_ok V z)
  rw [profile_eval m n l a r e] at A
  rw [other_eval,profile_eval m n l a r e,sub_sq_comm] at C
  exact ⟨A,C⟩

end
end Ruler170.Barrier
open Ruler170.Barrier
#check @checks_ok
#print axioms profile_eval
#print axioms remainder_ok
#print axioms checks_ok
