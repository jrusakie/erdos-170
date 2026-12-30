module

public import Ruler170.TreeCosInt

/-!
# Rational angles for the prices and endpoint tests

The grid has all forty window cuts. At a sample on the left half
we evaluate the cosine at the opposite, nonnegative argument.
-/

@[expose] public section
open Real Set

namespace Ruler170.Branches.Trees.Even
open Harmonic CosInt

def Fnum : ℕ := 5059129290065581
def Fden : ℕ := 4 * 2^50
def G : ℕ := 40 * 2^20

def sample (k j : ℕ) : ℤ := cosine (k*Fnum*(G/2-j)) (Fden*G)

def sineUp (k : ℕ) : ℤ :=
  cosine (k*Fnum*10^10-15707963268*Fden) (Fden*10^10) + 2*(tol:ℤ)

noncomputable section

def point (j : ℕ) : ℝ := (j:ℝ)/G

theorem Gpos : 0 < (G:ℝ) := by norm_num [G]
theorem Fpos : 0 < (Fden:ℝ) := by norm_num [Fden]

theorem angle_eq (k : ℕ) : angle k = ((k*Fnum:ℕ):ℝ)/Fden := by
  norm_num [angle,freq,Fnum,Fden]
  ring

theorem angle_pos {k : ℕ} (h : 2 ≤ k) : 0 < angle k := by
  have : 0 < k := by omega
  unfold angle freq
  positivity

theorem point_half : point (G/2) = 1/2 := by norm_num [point,G]

theorem point_mono {a b : ℕ} (h : a ≤ b) : point a ≤ point b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) Gpos.le

theorem sample_error {k j : ℕ} (hk : k ≤ 40) (hj : j ≤ G/2) :
    |(sample k j:ℝ) - (S:ℝ)*cos (angle k*(point j-1/2))| ≤ tol := by
  have b : k*Fnum*(G/2-j) ≤ 64*(Fden*G) := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_right Fnum hk) (Nat.sub_le (G/2) j)).trans ?_
    decide
  have e := cosine_error (by decide : 0 < Fden*G) b
  have u : ((k*Fnum*(G/2-j):ℕ):ℝ)/((Fden*G:ℕ):ℝ) =
      -(angle k*(point j-1/2)) := by
    rw [Nat.cast_mul,Nat.cast_sub hj,Nat.cast_mul (α := ℝ) Fden,angle_eq]
    unfold point
    have := Fpos
    have := Gpos
    rw [show ((G/2:ℕ):ℝ) = (G:ℝ)/2 by norm_num [G]]
    field_simp
    ring
  rw [u,cos_neg] at e
  exact e

theorem sine_upper {k : ℕ} (lo : 2 ≤ k) (hi : k ≤ 40) :
    (S:ℝ)*sin (angle k) ≤ (sineUp k:ℝ) := by
  have a : 15707963268*Fden ≤ k*Fnum*10^10 := by
    unfold Fden Fnum
    omega
  have b : k*Fnum*10^10-15707963268*Fden ≤ 64*(Fden*10^10) := by
    unfold Fden Fnum
    omega
  have e := cosine_error (by decide : 0 < Fden*10^10) b
  have eq : ((k*Fnum*10^10-15707963268*Fden:ℕ):ℝ) / ((Fden*10^10:ℕ):ℝ) =
      angle k - 1.5707963268 := by
    rw [Nat.cast_sub a,angle_eq]
    push_cast
    have := Fpos
    field_simp
    ring
  rw [eq] at e
  have u : |(angle k - π/2) - (angle k - 1.5707963268)| ≤ 1/10^9 := by
    rw [abs_le]
    constructor <;> linarith only [pi_gt_d20,pi_lt_d20]
  have h := mul_le_mul_of_nonneg_left (le_of_abs_le ((abs_cos_sub_cos_le _ _).trans u)) pos.le
  rw [cos_sub_pi_div_two,mul_sub] at h
  have t : (S:ℝ)*(1/10^9) = tol := by norm_num [S,tol]
  rw [t] at h
  unfold sineUp
  rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
  linear_combination h + (abs_le.mp e).1

end
end Ruler170.Branches.Trees.Even

open Ruler170.Branches.Trees.Even
#check @sample_error
#check @sine_upper
#print axioms sample_error
#print axioms sine_upper
