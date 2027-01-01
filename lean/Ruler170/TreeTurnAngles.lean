module

public import Ruler170.TreeCartesian

/-!
# Shared signed trigonometric evaluations for the orientation

The centre and the width of an arc use thousandths of a radian.
The sine estimate includes the error of the rational value of π/2.
-/

@[expose] public section
open Real Set

namespace Ruler170.Branches.Trees.Turn
open Harmonic CosInt Ruler170.Branches.Trees.Even

def cs (p : ℤ) (q : ℕ) : ℤ := cosine p.natAbs q

def sn (p : ℤ) (q : ℕ) : ℤ := cs (10^10*p - 15707963268*q) (10^10*q)

def sineF (k : ℕ) := sn (k*Fnum) Fden

noncomputable section

theorem cs_error {p : ℤ} {q : ℕ} (u : 0 < q) (e : p.natAbs ≤ 64*q) :
    |(cs p q:ℝ) - (S:ℝ)*cos ((p:ℝ)/q)| ≤ tol := by
  have H := cosine_error u e
  have h : (0:ℝ) < q := by exact_mod_cast u
  rw [cast_abs,← abs_of_pos h,← abs_div,cos_abs] at H
  exact H

theorem sn_error {p : ℤ} {q : ℕ} (u : 0 < q) (e : p.natAbs ≤ 60*q) :
    |(sn p q:ℝ) - (S:ℝ)*sin ((p:ℝ)/q)| ≤ 2*(tol:ℝ) := by
  have H := cs_error (p := 10^10*p-15707963268*q)
    (q := 10^10*q) (by positivity) (by omega)
  have f : (0:ℝ) < q := by exact_mod_cast u
  have j : ((10^10*p-15707963268*q:ℤ):ℝ)/((10^10*q:ℕ):ℝ) = (p:ℝ)/q-1.5707963268 := by
    push_cast
    field_simp
    ring
  rw [j] at H
  have d : |((p:ℝ)/q-1.5707963268)-((p:ℝ)/q-π/2)| ≤ 1/10^9 := by
    rw [abs_le]
    constructor <;> linarith only [pi_gt_d20,pi_lt_d20]
  have z := mul_le_mul_of_nonneg_left ((abs_cos_sub_cos_le _ _).trans d) pos.le
  rw [cos_sub_pi_div_two,← abs_of_pos pos,← abs_mul,mul_sub] at z
  have c := (abs_sub_le _ _ _).trans (add_le_add H z)
  unfold sn
  exact c.trans (by norm_num [S,tol])

theorem sineF_error {k : ℕ} (e : k ≤ 40) :
    |(sineF k:ℝ) - (S:ℝ)*sin (angle k)| ≤ 2*(tol:ℝ) := by
  have q : ((k:ℤ)*Fnum).natAbs ≤ 60*Fden := by unfold Fnum Fden; omega
  have H := sn_error (by decide : 0 < Fden) q
  rw [angle_eq]
  push_cast at H ⊢
  exact H

theorem scaled_error {Z W A X M : ℤ} {v : ℝ} (a : 0 ≤ A)
    (h : |(Z:ℝ) - (S:ℝ)*v| ≤ (W:ℝ))
    (e : |(S:ℤ)*X - A*Z| + A*W ≤ M*S) :
    |(X:ℝ) - (A:ℝ)*v| ≤ (M:ℝ) := by
  have k : |(S:ℝ)*(X:ℝ) - (A:ℝ)*Z| + (A:ℝ)*W ≤ (M:ℝ)*S := by exact_mod_cast e
  have P := pos
  rw [abs_le] at h ⊢
  have c := mul_le_mul_of_nonneg_left h.1 (show (0:ℝ) ≤ A by exact_mod_cast a)
  have d := mul_le_mul_of_nonneg_left h.2 (show (0:ℝ) ≤ A by exact_mod_cast a)
  constructor <;> apply le_of_mul_le_mul_left _ P
  · linarith only [k,c,neg_le_abs ((S:ℝ)*(X:ℝ) - (A:ℝ)*Z)]
  linarith only [k,d,le_abs_self ((S:ℝ)*(X:ℝ) - (A:ℝ)*Z)]

theorem box_upper {k : ℕ} (lo : 2 ≤ k) (hi : k ≤ 40) {C U : ℤ}
    (b : 2*(Fden:ℤ)*(C*sineF k + |C| * (2*(tol:ℤ))) ≤ U*(k*Fnum:ℕ)*S) :
    (C:ℝ)*box (angle k) ≤ (U:ℝ) := by
  have E := mul_le_mul_of_nonneg_left (sineF_error hi) (abs_nonneg (C:ℝ))
  rw [← abs_mul] at E
  have r : 2*(Fden:ℝ)*(C*sineF k + |(C:ℝ)| * (2*(tol:ℝ))) ≤ U*((k*Fnum:ℕ):ℝ)*S :=
    by exact_mod_cast b
  have T := angle_pos lo
  rw [box,ite_eq_right T.ne',← mul_div_assoc,div_le_iff₀ T]
  apply le_of_mul_le_mul_left _ (mul_pos Fpos pos)
  have z := mul_le_mul_of_nonneg_left (abs_le.mp E).1 Fpos.le
  have eq : (Fden:ℝ)*angle k = ((k*Fnum:ℕ):ℝ) := by
    rw [angle_eq,mul_div_cancel₀ _ Fpos.ne']
  rw [← eq] at r
  linarith only [z,r]

end
end Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Turn
#print axioms cs_error
#print axioms sn_error
#print axioms sineF_error
#print axioms scaled_error
#print axioms box_upper
