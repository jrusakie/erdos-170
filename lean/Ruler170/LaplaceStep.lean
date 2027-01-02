module

public import Ruler170.LaplaceInteger
public import Ruler170.JetRound

/-!
# Rounded complex powers with a contractive exact multiplier
-/

@[expose] public section
open Real Set
namespace Ruler170.Harmonic.Laplace.Gaussian

def unit : ℕ := 10^18
def quot (a : Gaussian) (d : ℕ) : Gaussian := ⟨a.x/d,a.y/d⟩
def seed (z : Gaussian) (d : ℕ) : Gaussian :=
  ((z.poly d 21).scale unit).quot (denom d 21)
def steps (h : Gaussian) : ℕ → Gaussian
  | 0 => ⟨unit,0⟩
  | n+1 => ((h.steps n).mul h).quot unit

noncomputable section

theorem unit_pos : 0 < unit := by decide

theorem quot_error (a : Gaussian) {d : ℕ} (p : 0 < d) :
    ‖(a.quot d).val - a.val / d‖ ≤ 2 := by
  have t (m : ℤ) := Jets.floor_cost m (d:ℤ) (by exact_mod_cast p)
  simp only [Int.cast_natCast] at t
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.sub_im,Complex.div_natCast_re,
    Complex.div_natCast_im,val_x,val_y,quot]
  linarith only [t a.x,t a.y]

theorem seed_error (z : Gaussian) {d : ℕ} (p : 0 < d) (h : z.weight ≤ d) :
    ‖(z.seed d).val - unit * Complex.exp (z.val / d)‖ ≤ 3 := by
  have b : 0 < denom d 21 := by unfold denom; positivity
  have a := quot_error ((z.poly d 21).scale unit) b
  rw [val_scale,Int.cast_natCast,mul_comm (z.poly d 21).val,mul_div_assoc] at a
  let c := (unit:ℂ) * ((z.poly d 21).val / denom d 21)
  rw [← dist_eq_norm]
  apply (dist_triangle _ c _).trans
  rw [dist_eq_norm,dist_eq_norm]
  have e : ‖c - unit * Complex.exp (z.val / d)‖ ≤ 1 := by
    unfold c
    rw [← mul_sub,norm_mul,Complex.norm_natCast,norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left (poly_error z p h) (Nat.cast_nonneg unit)).trans
      (by norm_num [unit])
  unfold seed
  unfold c at e ⊢
  linarith only [a,e]

private theorem next_error {x y w : ℂ} {n : ℕ} (hn : n ≤ 400)
    (sx : ‖x - unit * w^n‖ ≤ 8*n) (sy : ‖y - unit*w‖ ≤ 3) (sw : ‖w‖ ≤ 1) :
    ‖x*y/unit - unit*w^(n+1)‖ ≤ 8*(n:ℝ) + 6 := by
  have t : ‖x‖ ≤ 2*(unit:ℝ) := by
    have r := norm_le_norm_sub_add x ((unit:ℂ)*w^n)
    rw [norm_mul,Complex.norm_natCast,norm_pow] at r
    have b : (n:ℝ) ≤ 400 := by exact_mod_cast hn
    have j : ‖w‖^n ≤ 1 := pow_le_one₀ (norm_nonneg _) sw
    have u : (4000:ℝ) ≤ unit := by norm_num [unit]
    linarith only [r,sx,b,u,mul_le_mul_of_nonneg_left j (Nat.cast_nonneg (α := ℝ) unit)]
  have u : 0 < (unit:ℝ) := by exact_mod_cast unit_pos
  have e : (unit:ℂ) ≠ 0 := by exact_mod_cast unit_pos.ne'
  rw [show x*y/unit - unit*w^(n+1) =
      (x-unit*w^n)*w + x/unit*(y-unit*w) by rw [pow_succ]; field_simp; ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_div,Complex.norm_natCast]
  apply add_le_add
  · exact (mul_le_of_le_one_right (norm_nonneg _) sw).trans sx
  have h := (div_le_iff₀ u).mpr t
  exact (mul_le_mul h sy (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem steps_error {a : Gaussian} {w : ℂ} (ha : ‖a.val - unit*w‖ ≤ 3)
    (hw : ‖w‖ ≤ 1) {n : ℕ} (hn : n ≤ 400) :
    ‖(a.steps n).val - unit*w^n‖ ≤ 8*(n:ℝ) := by
  induction n with
  | zero =>
    have e : (Gaussian.mk unit 0).val = (unit:ℂ) := by apply Complex.ext <;> simp
    simp [steps,e]
  | succ n ih =>
    have b := next_error (n := n) (by omega) (ih (by omega)) ha hw
    have c := quot_error ((a.steps n).mul a) unit_pos
    rw [val_mul] at c
    rw [steps,← dist_eq_norm]
    apply (dist_triangle _ ((a.steps n).val * a.val / unit) _).trans
    rw [dist_eq_norm,dist_eq_norm,Nat.cast_succ]
    linarith only [b,c]

end
end Ruler170.Harmonic.Laplace.Gaussian
open Ruler170.Harmonic.Laplace.Gaussian
#check @steps_error
#print axioms seed_error
#print axioms steps_error
