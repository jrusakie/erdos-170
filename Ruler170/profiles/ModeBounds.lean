module

public import Profiles.Mode

/-! # The angular errors and the three lower bounds on squared real roots -/
@[expose] public section
open Real
namespace Ruler170.Example
open Rotation

private theorem cmp {u z l h : ℝ} (hz : 0 < z) (hl : (l-3133/5000)*z < (u-3133/5000)*z)
    (hu : (u-3133/5000)*z < (h-3133/5000)*z) : l < u ∧ u < h :=
  by
    constructor
    · linarith only [lt_of_mul_lt_mul_right hl hz.le]
    · linarith only [lt_of_mul_lt_mul_right hu hz.le]

theorem near1 : 17/1000 < mode (t 1) ∧ mode (t 1) < 19/1000 := by
  obtain ⟨hl,hu⟩ := certified row1
  obtain ⟨ht,ht'⟩ := t_window (k:=1) le_rfl (by decide)
  have he := exact_at 1
  norm_num only [Int.cast_neg,Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one] at hl hu ht ht'
  apply cmp (z:=t 1) <;> linarith only [hl,hu,ht,ht',he]

theorem near2 : 714/1000 < mode (t 2) ∧ mode (t 2) < 716/1000 := by
  obtain ⟨hl,hu⟩ := certified row2
  obtain ⟨ht,ht'⟩ := t_window (k:=2) (by decide) (by decide)
  have he := exact_at 2
  norm_num only [Int.cast_ofNat,Nat.cast_ofNat] at hl hu ht ht'
  apply cmp (z:=t 2) <;> linarith only [hl,hu,ht,ht',he]

theorem near3 : 725/1000 < mode (t 3) ∧ mode (t 3) < 733/1000 := by
  obtain ⟨hl,hu⟩ := certified row3
  obtain ⟨ht,ht'⟩ := t_window (k:=3) (by decide) le_rfl
  have he := exact_at 3
  norm_num only [Int.cast_ofNat,Nat.cast_ofNat] at hl hu ht ht'
  apply cmp (z:=t 3) <;> linarith only [hl,hu,ht,ht',he]

theorem at_mode {θ : ℝ} (hθ : BestAngle θ) {k : ℕ} (h₁ : 1 ≤ k) (h₂ : k ≤ 3) :
    |mode (k*θ)-mode (t k)| ≤ 4/1000*(k:ℝ) := by
  obtain ⟨hl,hu⟩ := t_window h₁ h₂
  obtain ⟨he,hf⟩ := angle_window hθ
  apply (mode_lip ..).trans
  rw [abs_le]
  have hk := Nat.cast_nonneg (α:=ℝ) k
  constructor <;> linarith only [hl,hu,hk,mul_le_mul_of_nonneg_right he.le hk,
    mul_le_mul_of_nonneg_right hf.le hk]

theorem moments {θ : ℝ} (hθ : BestAngle θ) :
    13/1000 < mode θ ∧ mode θ < 23/1000 ∧
    706/1000 < mode (2*θ) ∧ mode (2*θ) < 724/1000 ∧
    713/1000 < mode (3*θ) ∧ mode (3*θ) < 745/1000 := by
  have h1 := abs_le.mp (at_mode hθ (k:=1) le_rfl (by decide))
  have h2 := abs_le.mp (at_mode hθ (k:=2) (by decide) (by decide))
  have h3 := abs_le.mp (at_mode hθ (k:=3) (by decide) le_rfl)
  norm_num at h1 h2 h3
  exact ⟨by linarith [near1],by linarith [near1],by linarith [near2],
    by linarith [near2],by linarith [near3],by linarith [near3]⟩

theorem sinc_two {θ : ℝ} (hθ : BestAngle θ) : 2*sinc (2*θ) < 1/10 := by
  have hp := Real.pi_pos.trans_le hθ.1.1
  have he : sin θ = θ*cos θ := by
    have hh := derivative_zero hθ
    unfold critical at hh
    exact (sub_eq_zero.mp hh).symm
  have hs := sin_sq_add_cos_sq θ
  rw [he,mul_pow] at hs
  have hθ' := (angle_window hθ).1
  have hc : cos θ ^ 2 < 1/20 := by
    by_contra! h
    have hh : 19 < θ^2 := by nlinarith
    nlinarith only [hs,h,mul_lt_mul_of_pos_right hh (show 0 < cos θ ^ 2 by linarith)]
  rw [sinc_of_ne_zero (show 2*θ ≠ 0 by positivity),sin_two_mul,he]
  field_simp
  nlinarith only [hc]

theorem sinc_three {θ : ℝ} (hθ : BestAngle θ) : 2*sinc (3*θ) < 15/100 := by
  have hp := Real.pi_pos.trans_le hθ.1.1
  rw [sinc_of_ne_zero (show 3*θ ≠ 0 by positivity),←mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith only [sin_le_one (3*θ),(angle_window hθ).1]

theorem barriers {θ : ℝ} (hθ : BestAngle θ) :
    (659/1000:ℝ)^2 < mode θ^2 - 2*sinc θ ∧
    (630/1000:ℝ)^2 < mode (2*θ)^2 - 2*sinc (2*θ) ∧
    (590/1000:ℝ)^2 < mode (3*θ)^2 - 2*sinc (3*θ) := by
  obtain ⟨_,_,h2,_,h3,_⟩ := moments hθ
  refine ⟨?_,?_,?_⟩
  · linarith only [sample_sinc,hθ.2 (9/2),sq_nonneg (mode θ)]
  · nlinarith only [sinc_two hθ,h2]
  · nlinarith only [sinc_three hθ,h3]
end Ruler170.Example
#print axioms Ruler170.Example.moments
#print axioms Ruler170.Example.barriers
