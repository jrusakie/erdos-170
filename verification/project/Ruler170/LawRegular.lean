module

public import Ruler170.LawTiny

/-! Coste uniforme de la parte regular después de retirar los cambios de pendiente. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Law
open Wide.Kink


theorem column {b : ℝ} (l : 0.16019 ≤ b) (r : b ≤ 0.1602) {k : Tilt} (p : Profiles k)
    (e : p.Even) (h : Light k) (f g : Test)
    (u : ∀ x ∈ Wide.pad, |f.val x| ≤ 0.00023)
    (v : ∀ x ∈ Wide.pad, |g.val x| ≤ 0.000164) :
    Shares.power (contours p b f g) ≤ 0.0008^2 := by
  have U := Wide.flux_inc (k := -4) (by norm_num)
    (by norm_num : (0.05:ℝ) ≤ 1.11) u
  have V := Wide.flux_inc (k := 4) (by norm_num)
    (by norm_num : (0.05:ℝ) ≤ 1.11) v
  have T := (exp_le_exp.mpr (by norm_num : (4:ℝ)*1.11 ≤ 4*1.16)).trans Wide.br11600.up.2
  rw [Wide.flux_sub] at U V
  have F := Wide.left_price r f
  have G := Wide.right_price l g
  unfold Wide.weighted at F G
  apply (Wide.pair_bound (α := 5/4) (γ := 5) p (by linarith only [l]) e
    (by norm_num) (by norm_num) (by norm_num) h f g).trans
  linarith only [U,V,T,F,G,Wide.br500.down.2,exp_pos (-4*1.11),exp_pos (4*0.05)]

theorem fee_bound {b c a e A E : ℝ} (h : 0.16019 ≤ b) (l : b ≤ c) (r : c ≤ 1)
    (x : |a| ≤ A) (y : |e| ≤ E) :
    fee b c a e ≤ 1.09*(A^2/0.055+E^2*1.584)+2*A*E := by
  have j : 0.055 ≤ Borel.weight b c := by
    have H := Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (sub_nonneg.mpr l))
    unfold Borel.weight
    linarith only [H]
  have z : Borel.weight b c ≤ 1.584 := by
    apply le_trans _ (right_weight h)
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [r])) (by norm_num)
  have a1 := pow_le_pow_left₀ (abs_nonneg _) x 2
  have e1 := pow_le_pow_left₀ (abs_nonneg _) y 2
  rw [sq_abs] at a1 e1
  have N := (div_le_div_of_nonneg_right a1 (weight_pos b c).le).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) j)
  have M := mul_le_mul e1 z (weight_pos _ _).le (sq_nonneg _)
  have P := mul_le_mul x y (abs_nonneg _) ((abs_nonneg _).trans x)
  rw [← abs_mul] at P
  rw [fee]
  linarith only [N,M,(abs_le.mp P).1]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)
    {k : Tilt} (p : Profiles k) (v : p.Even)
include d v

theorem single (m : pulses p u ≤ 8.1e-9) {c a e L H R : ℝ} (l : u.b ≤ c) (r : c ≤ 1)
    (x : |a| ≤ L) (y : |e| ≤ H) (q : 1.09*(L^2/0.055+H^2*1.584)+2*L*H ≤ R)
    (t : 0 ≤ R) :
    Shares.power (site p u.b c a e (pulse d)) ≤ R*8.1e-9 :=
  (pulse_site d p v c a e).trans
    (mul_le_mul ((fee_bound (begin_bound d).1 l r x y).trans q) m (power_pos _) t)

end Law

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Law.column
#check @Law.fee_bound
#check @Law.single
#print axioms Law.column
#print axioms Law.fee_bound
#print axioms Law.single
