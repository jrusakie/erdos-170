module

public import Ruler170.LaplaceFees

/-!
# Interpolation of a damped planar projection

Both Taylor remainders are expanded at the point being tested.
The linear terms cancel even when the interval is traversed backwards.
-/

@[expose] public section
open Real Set
noncomputable section
namespace Ruler170.Harmonic.Laplace
open Ruler170.Branches.Trees.Turn

def plane (X Y : ℝ) (z : ℂ) := X*z.re + Y*z.im

theorem plane_norm (X Y : ℝ) (z : ℂ) :
    |plane X Y z| ≤ (|X|+|Y|)*‖z‖ := by
  unfold plane
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (abs_nonneg _))

private theorem remainder {s : ℂ} {a x r : ℝ}
    (h : 0 ≤ s.re) (g : ‖s‖ ≤ r) (u : r ≤ 200)
    (hx : 0 ≤ x) (p : |a-x| ≤ 1/200) :
    ‖damp s a - damp s x - ↑(a-x)*(-s*damp s x)‖ ≤ r^2*(a-x)^2 := by
  have B : ‖-s * ↑(a-x)‖ ≤ 1 := by
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (g.trans u) p (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have f := Complex.norm_exp_sub_one_sub_id_le B
  have e : damp s a = damp s x * Complex.exp (-s * ↑(a-x)) := by
    rw [damp,damp,← Complex.exp_add,Complex.ofReal_sub]
    congr 1
    ring
  rw [e,show damp s x * Complex.exp (-s * ↑(a-x)) - damp s x - ↑(a-x)*(-s*damp s x)
      = damp s x * (Complex.exp (-s * ↑(a-x))-1- -s*↑(a-x)) by ring,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (damp_norm h hx)).trans
  apply f.trans
  rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) g 2) (sq_nonneg _)

private theorem tangent (X Y : ℝ) {s : ℂ} {a x r : ℝ}
    (h : 0 ≤ s.re) (g : ‖s‖ ≤ r) (u : r ≤ 200)
    (hx : 0 ≤ x) (p : |a-x| ≤ 1/200) :
    plane X Y (damp s a) ≤ plane X Y (damp s x) +
      (a-x)*plane X Y (-s*damp s x) + ((|X|+|Y|)*r^2)*(a-x)^2 := by
  have e := (le_abs_self _).trans ((plane_norm X Y _).trans
    (mul_le_mul_of_nonneg_left (remainder h g u hx p) (by positivity)))
  simp only [plane,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero] at e ⊢
  linarith only [e]

theorem chord_projection (X Y : ℝ) {s : ℂ} {a b r u v : ℝ}
    (h : 0 ≤ s.re) (g : ‖s‖ ≤ r) (hr : r ≤ 200)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (p : |b-a| ≤ 1/200)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (e : u+v=1) :
    u*plane X Y (damp s a) + v*plane X Y (damp s b) ≤
      plane X Y (damp s (u*a+v*b)) + (|X|+|Y|)*r^2/160000 := by
  let x := u*a+v*b
  have hx : 0 ≤ x := add_nonneg (mul_nonneg hu ha) (mul_nonneg hv hb)
  have i : |a-x| ≤ 1/200 := by
    rw [show a-x = -(v*(b-a)) by unfold x; linear_combination -a*e,
      abs_neg,abs_mul,abs_of_nonneg hv]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hu,e])).trans p
  have j : |b-x| ≤ 1/200 := by
    rw [show b-x = u*(b-a) by unfold x; linear_combination -b*e,
      abs_mul,abs_of_nonneg hu]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hv,e])).trans p
  have z := add_le_add (mul_le_mul_of_nonneg_left (tangent X Y h g hr hx i) hu)
    (mul_le_mul_of_nonneg_left (tangent X Y h g hr hx j) hv)
  let f := plane X Y (damp s x)
  let d := plane X Y (-s*damp s x)
  let k := (|X|+|Y|)*r^2
  have eq : u*(f+(a-x)*d+k*(a-x)^2)+v*(f+(b-x)*d+k*(b-x)^2) =
      f+k*(u*v)*(b-a)^2 := by
    have e' : u = 1-v := by linarith only [e]
    unfold x
    rw [e']
    ring
  apply z.trans
  change u*(f+(a-x)*d+k*(a-x)^2)+v*(f+(b-x)*d+k*(b-x)^2) ≤ f+k/160000
  rw [eq,add_le_add_iff_left,mul_assoc,div_eq_mul_one_div]
  have uv : u*v ≤ 1/4 := by nlinarith only [sq_nonneg (u-v),congrArg (fun t : ℝ ↦ t^2) e]
  have ab := pow_le_pow_left₀ (abs_nonneg _) p 2
  rw [sq_abs] at ab
  apply mul_le_mul_of_nonneg_left _ (by unfold k; positivity)
  exact (mul_le_mul uv ab (sq_nonneg _) (by norm_num)).trans (by norm_num)

end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#check @chord_projection
#print axioms chord_projection
