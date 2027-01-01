module

public import Ruler170.LaplaceStep

/-!
# Certified columns for a damped exponential

A parameter is a pair of integers in units of one hundred-millionth.
The same steps cover x, 1−x and 1+x for 0 ≤ x ≤ 1.
-/

@[expose] public section
open Real Set
namespace Ruler170.Harmonic.Laplace
open Ruler170.Branches.Trees.Turn

def D : ℕ := 10^8
def Allowed (b : Gaussian) : Prop := 0 ≤ b.x ∧ 0 < b.y ∧ b.weight ≤ 200*D
instance (b : Gaussian) : Decidable (Allowed b) := by unfold Allowed; infer_instance

def step (b : Gaussian) : Gaussian := (b.scale (-1)).seed (200*D)
def ray (b : Gaussian) (j : ℕ) := (step b).steps j

def xword (b : Gaussian) (f : ℕ → ℕ) : Word :=
  ⟨acc (fun j ↦ (ray b (f j)).x) 201,2*(Gaussian.unit:ℤ)⟩
def yword (b : Gaussian) (f : ℕ → ℕ) : Word :=
  ⟨acc (fun j ↦ (ray b (f j)).y) 201,2*(Gaussian.unit:ℤ)⟩

noncomputable section

def point (b : Gaussian) := b.val/D
def damp (s : ℂ) (x : ℝ) := Complex.exp (-s * x)

theorem re_point (b : Gaussian) : (point b).re = (b.x:ℝ) / D := by
  rw [point,Complex.div_natCast_re,Gaussian.val_x]

theorem im_point (b : Gaussian) : (point b).im = (b.y:ℝ) / D := by
  rw [point,Complex.div_natCast_im,Gaussian.val_y]

variable {b : Gaussian} (hb : Allowed b)
include hb

theorem Allowed.real : 0 ≤ (point b).re := by
  rw [re_point]
  exact div_nonneg (by exact_mod_cast hb.1) (by positivity)

theorem Allowed.imag : 0 < (point b).im := by
  rw [im_point]
  exact div_pos (by exact_mod_cast hb.2.1) (by norm_num [D])

omit hb in
theorem damp_norm {s : ℂ} {x : ℝ} (p : 0 ≤ s.re) (q : 0 ≤ x) :
    ‖damp s x‖ ≤ 1 := by
  rw [damp,Complex.norm_exp,exp_le_one_iff,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,Complex.neg_re]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p) q

theorem ray_error {j : ℕ} (hj : j ≤ 400) :
    ‖(ray b j).val - Gaussian.unit * damp (point b) (tick j)‖ ≤ 3200 := by
  have t : (b.scale (-1)).weight ≤ ((200*D:ℕ):ℤ) := by
    simpa [Gaussian.scale,Gaussian.weight] using hb.2.2
  have c := Gaussian.seed_error _ (by decide : 0 < 200*D) t
  rw [Gaussian.val_scale,Int.cast_neg,Int.cast_one,
    show b.val * -(1:ℂ) / ↑(200*D:ℕ) = -(point b)*(↑((1:ℝ)/200):ℂ) by
      unfold point; push_cast; ring] at c
  have r := Gaussian.steps_error c
    (damp_norm hb.real (by norm_num : (0:ℝ) ≤ 1/200)) hj
  rw [← Complex.exp_nat_mul,show (j:ℂ) * (-(point b)*(↑((1:ℝ)/200):ℂ)) =
    -(point b)*↑(tick j) by unfold tick; push_cast; ring] at r
  exact r.trans (by have h : (j:ℝ) ≤ 400 := by exact_mod_cast hj
                    linarith)

theorem ray_components {j : ℕ} (hj : j ≤ 400) :
    |((ray b j).x:ℝ) - Gaussian.unit * (damp (point b) (tick j)).re| ≤ 3200 ∧
    |((ray b j).y:ℝ) - Gaussian.unit * (damp (point b) (tick j)).im| ≤ 3200 := by
  have r := ray_error hb hj
  simpa only [Complex.sub_re,Complex.sub_im,Gaussian.val_x,Gaussian.val_y,
    Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero,add_zero] using
      And.intro ((Complex.abs_re_le_norm _).trans r) ((Complex.abs_im_le_norm _).trans r)

theorem ray_bound {j : ℕ} (hj : j ≤ 400) :
    |(ray b j).x| ≤ 2*(Gaussian.unit:ℤ) ∧ |(ray b j).y| ≤ 2*(Gaussian.unit:ℤ) := by
  have z := norm_le_norm_sub_add (ray b j).val
    ((Gaussian.unit:ℂ) * damp (point b) (tick j))
  rw [norm_mul,Complex.norm_natCast] at z
  have l := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) Gaussian.unit)
    (damp_norm hb.real (by unfold tick; positivity : 0 ≤ tick j))
  have v : ‖(ray b j).val‖ ≤ 2*(Gaussian.unit:ℝ) := by
    have e : (3200:ℝ) ≤ Gaussian.unit := by norm_num [Gaussian.unit]
    linarith only [ray_error hb hj,z,l,e]
  have r := (Complex.abs_re_le_norm _).trans v
  have i := (Complex.abs_im_le_norm _).trans v
  rw [Gaussian.val_x] at r
  rw [Gaussian.val_y] at i
  exact_mod_cast And.intro r i

theorem word_rep {f : ℕ → ℕ} (h : ∀ j < 201, f j ≤ 400) :
    (xword b f).Rep (fun j ↦ (ray b (f j)).x) ∧
    (yword b f).Rep (fun j ↦ (ray b (f j)).y) :=
  ⟨⟨acc_eq _ _,fun j hj ↦ (ray_bound hb (h j hj)).1⟩,
   ⟨acc_eq _ _,fun j hj ↦ (ray_bound hb (h j hj)).2⟩⟩

end
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#check @ray_components
#print axioms ray_error
#print axioms word_rep
