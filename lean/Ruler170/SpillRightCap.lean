module

public import Ruler170.SpillCrossCost

/-! La potencia del segundo sumando es a lo sumo 0,33 desde t=0,30. -/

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

theorem span_exp {l h r s t a b L H R S : ℝ} (X : Bracket a l h r s) (Y : Bracket b L H R S)
    (e : t ∈ Icc a b) : exp (4*t) ∈ Icc l H :=
  ⟨X.up.1.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left e.1 (by norm_num))),
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left e.2 (by norm_num))).trans Y.up.2⟩

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem plus_cost {t : ℝ} (h : 0 ≤ t) :
    Spectral.weight (rightSide u.b (shift (-t) u.shape)) ≤ 0.92 * exp (-4*t) := by
  rw [right_exact]
  have C := right_scale (begin_bound d).1
  have P : 0.055 * exp (-4*u.b) * flux u.shape 4 1 ≤ 0.92 := by
    have E : 0 ≤ flux u.shape 4 1 := (flux_zero u.shape 4).symm.trans_le
      (flux_mono u.shape 4 zero_le_one)
    apply (mul_le_mul_of_nonneg_right C E).trans
    linarith only [(shape_totals10000 d).up]
  refine (mul_le_mul_of_nonneg_left (plus_move u h) (by positivity)).trans ?_
  rw [mul_comm (exp _) (flux _ _ _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right P (exp_pos _).le

theorem minus_cost {t z p m c : ℝ} (h : t ≤ 1) (l : t-0.05 ≤ z)
    (q : Totals u.shape z p m) (r : 0 ≤ m) (a : 0.029 * m ≤ 4*c) :
    Spectral.weight (rightSide u.b (mirrorAt t u.shape)) ≤ c * exp (4*t) := by
  rw [right_exact,minus_move u (le_trans (by norm_num) (begin_bound d).1) h,
    mul_comm (exp _) (flux _ _ _),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have T := flux_mono u.shape (-4) l
  have U : flux u.shape (-4) (t-0.05) ≤ m/4 := by linarith only [q.down,T]
  exact (mul_le_mul_of_nonneg_left U (by positivity)).trans
    ((mul_le_mul_of_nonneg_right (right_scale (begin_bound d).1) (by positivity)).trans
      (by linarith only [a]))

theorem right_cost {t : ℝ} (h : t ∈ Icc (0.30:ℝ) 1) :
    Spectral.weight (rightSide u.b (u.fourth t)) ≤ 0.33 := by
  have P := plus_cost d (t := t) (le_trans (by norm_num) h.1)
  unfold Front.fourth
  rcases le_total t 0.35 with l|l
  · have Q := minus_cost d h.2 (by linarith only [l] : t-0.05 ≤ 0.3)
      (shape_totals3000 d) (c := 0.00042) (by norm_num) (by norm_num)
    exact fit_pair _ _ P Q le_rfl le_rfl (span_exp br3000 br3500
      ⟨le_trans (by norm_num) h.1,l⟩) (r := 0.0215) (v := 47)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total t 0.51 with j|j
  · have Q := minus_cost d h.2 (by linarith only [j] : t-0.05 ≤ 0.46)
      (shape_totals4600 d) (c := 0.00135) (by norm_num) (by norm_num)
    exact fit_pair _ _ P Q le_rfl le_rfl (span_exp br3500 br5100 ⟨l,j⟩)
      (r := 0.039) (v := 26)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have Q := minus_cost d h.2 (by linarith only [h.2] : t-0.05 ≤ 1)
    (shape_totals10000 d) (c := 0.00355) (by norm_num) (by norm_num)
  exact fit_pair _ _ P Q le_rfl le_rfl (span_exp br5100 br10000 ⟨j,h.2⟩)
    (r := 0.062) (v := 16.2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.plus_cost
#check @Wide.minus_cost
#check @Wide.right_cost
#print axioms Wide.plus_cost
#print axioms Wide.minus_cost
#print axioms Wide.right_cost
