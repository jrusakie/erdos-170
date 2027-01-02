module

public import Ruler170.LawInside

/-! Error del perfil ajustado en la prolongación exterior de la tabla. -/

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

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Gap

theorem error_pair {z z' v v' f f' g g' : ℝ} (a : |z| ≤ 2) (c : |v| ≤ 2)
    (w : |z'-z| ≤ 6e-12) (l : |v'-v| ≤ 1e-12) (p : |f| ≤ 50) (q : |g| ≤ 98)
    (i : |f'-f| ≤ 2e-12) (j : |g'-g| ≤ 4e-12) :
    |z*f+v*g-(z'*f'+v'*g')| ≤ 4.2e-10 := by
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (Jets.simple a p w i),abs_le.mp (Jets.simple c q l j)]

open Stationary Stationary.Solution

variable {a b : ℝ} {h w g : ℝ → ℝ} (S : Solution a b h w) (P : Variation a b h g)

include S P

theorem outside {β x : ℝ} (hβ : |β| ≤ 0.01) (hx : x ∈ Icc (1:ℝ) 1.16) :
    |(basisOf S P β).adjusted.val x - extensionO β x| ≤ 4.2e-10 := by
  have b1 := hβ.trans (by norm_num : (0.01:ℝ) ≤ 1)
  have u := tip_error S b1
  have k := inverse_error S
  have r : |1/a-β/a^2| ≤ 2 := by
    rw [abs_le]
    unfold tip inverse inverseSq at u
    constructor <;> linarith only [abs_le.mp u,abs_le.mp hβ]
  have s : |β/a| ≤ 2 := by
    rw [← mul_one_div,abs_mul]
    have w : |1/a| ≤ 2 := by
      unfold inverse at k
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp k]
    exact (mul_le_mul b1 w (abs_nonneg _) zero_le_one).trans (by norm_num)
  have j : |β*inverse-β/a| ≤ 1e-12 := by
    rw [abs_sub_comm,← mul_one_div,← mul_sub,abs_mul]
    simpa using mul_le_mul b1 k (abs_nonneg _) zero_le_one
  have l := primal_entry S
  have w := dual_entry S
  have t := response_entry S P
  have p := slope_entry S P
  have H := hx.2.trans (by norm_num : (1.16:ℝ) ≤ 2)
  rw [beyond_eq S P β hx,beyond,extendCalc,extensionO,
    show (a-β)/a^2 = 1/a-β/a^2 by have e := S.1.atom_pos; field_simp]
  refine error_pair r s (by rwa [abs_sub_comm]) j ?_ ?_ ?_ ?_
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp (l.conv_bound w S.1.start x)]
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp (l.conv_bound t S.1.start x),
      abs_le.mp (p.conv_bound w S.1.start x)]
  · rw [sub_sub_sub_cancel_left]
    exact l.conv w H
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (l.conv t H),abs_le.mp (p.conv w H)]

theorem left_back {β x : ℝ} (v : |β| ≤ 0.01) (hx : x ∈ Icc (1:ℝ) 1.16) :
    |(flatLeft (basisOf S P β)).val x - (extensionO β x - Gap.beginX β)| ≤ 5e-10 := by
  have E := outside S P v hx
  have H := adjusted_knot S P (v.trans (by norm_num))
  rw [flatLeft,sub_val,scale_val,jump_value]
  change |(basisOf S P β).adjusted.val x - (basisOf S P β).adjusted.val b *
    (if b ≤ x then 1 else 0) - _| ≤ _
  rw [ite_eq_left ((axis_one S.1.start).trans hx.1),mul_one,abs_le]
  constructor <;> linarith only [abs_le.mp E,abs_le.mp H]

end Law

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Law.outside
#check @Law.left_back
#print axioms Law.outside
#print axioms Law.left_back
