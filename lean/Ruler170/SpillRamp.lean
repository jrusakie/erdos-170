module

public import Ruler170.SpillPair

/-! Crecimiento de h por una sola franja de longitudes perdidas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Wide

open Enclose Exact.Short Stationary Stationary.Solution

section
variable {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w)
include S

theorem drop {x y : ℝ} (e : x ≤ y) (t : ℝ) :
    h t*h (t+x)-h t*h (t+y) ≤ strip (1-y) (1-x) 2.56 t := by
  rcases le_or_gt (t+y) 1 with q|q
  · have m := S.1.monotone (show t+x ∈ Iic 1 from (add_le_add_right e t).trans q) q
      (add_le_add_right e t)
    exact (sub_nonpos.mpr (mul_le_mul_of_nonneg_left m (S.1.nonneg t))).trans
      (strip_pos (by norm_num) t)
  rw [S.1.off _ (fun j ↦ q.not_ge j.2),mul_zero,sub_zero]
  rcases le_or_gt (t+x) 1 with l|l
  · rw [strip,indicator_of_mem (show t ∈ Icc (1-y) (1-x) from
      ⟨by linarith only [q],by linarith only [l]⟩)]
    exact (mul_le_mul (S.h_top t) (S.h_top _) (S.1.nonneg _) (by norm_num)).trans (by norm_num)
  rw [S.1.off _ (fun j ↦ l.not_ge j.2),mul_zero]
  exact strip_pos (by norm_num) _

theorem increment {x y : ℝ} (l : b ≤ x) (e : x ≤ y) (r : y ≤ 1) :
    h y-h x ≤ 4.1*(y-x) := by
  have E : Stationary.corr h h x - Stationary.corr h h y ≤ 2.56*(y-x) := by
    unfold Stationary.corr
    rw [← integral_sub (S.1.piece.product S.1.integrable x)
      (S.1.piece.product S.1.integrable y)]
    apply (integral_mono ((S.1.piece.product S.1.integrable x).sub
      (S.1.piece.product S.1.integrable y)) (strip_int _ _ _) (drop S e)).trans_eq
    rw [strip_eval (sub_le_sub_left e 1)]
    ring
  have X : a*h x+Stationary.corr h h x = 1 := S.1.eqn x ⟨l,e.trans r⟩
  have Y : a*h y+Stationary.corr h h y = 1 := S.1.eqn y ⟨l.trans e,r⟩
  have low := (Enclose.verified_residuals.narrow.toTables.narrow S).1
  apply le_of_mul_le_mul_left _ S.1.atom_pos
  linarith only [E,X,Y,mul_le_mul_of_nonneg_right low (sub_nonneg.mpr e),e]

end

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d in
theorem ramp {y : ℝ} (hy : y ∈ Icc u.b 1) :
    |u.shape.val y| ≤ 4.1*(y-0.16)+0.033 := by
  obtain ⟨w,S⟩ := d.stationary
  have R := increment S le_rfl hy.1 hy.2
  rw [S.1.boundary,sub_zero] at R
  change |u.h y+u.β*u.p y| ≤ _
  apply (abs_add_le ..).trans
  rw [abs_of_nonneg (S.1.nonneg _),abs_mul]
  have C := mul_le_mul (beta_cap d) (S.p_top d.variation y) (abs_nonneg _) (by norm_num)
  linarith only [R,C,(begin_bound d).1]

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.increment
#check @Wide.ramp
#print axioms Wide.increment
#print axioms Wide.ramp
