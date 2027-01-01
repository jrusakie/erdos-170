module

public import Ruler170.ReserveFactors

/-! Ecuación exacta de la correlación desplazada y error de las tablas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Reserve
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact


open Stationary.Solution Gap
variable {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w)

include S

theorem back_read {g : ℝ → ℝ} (P : Variation a b h g)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.16) :
    a * fixedD 0 (-t) = a * Stationary.corr h w t +
      ∫ x in (1:ℝ)..1+t, S.extension.val x := by
  rw [fixedD,basis,basis_exists.choose_spec S P,(solution_ends S P 0).backward ht,
    adjust_inside,shape_last _ _ _ ⟨by linarith only [S.1.start_pos],le_rfl⟩,
    intervalIntegral.integral_of_le (le_add_of_nonneg_right ht.1)]
  change a * (Stationary.corr (h + (0:ℝ) • g) (w - (0:ℝ) • Yinside S P) t +
    (1/a - 0/a^2) * ∫ x in Ioc 1 (1+t), S.extension.val x - 0*(S.answerY P).val x) = _
  simp only [zero_smul,add_zero,sub_zero,zero_mul,zero_div]
  have z := S.1.atom_pos
  field_simp

omit S in
theorem W_ident {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)
    (Q : Solution u.a u.b u.h w) : u.W = Q.extension := by
  rw [exactSource_eq A Z Q d.variation] at d
  exact d.first

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

omit S in
theorem pair_read (Q : Solution u.a u.b u.h w) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.16) :
    (delta u (pair u)).val t =
      u.a*(Stationary.corr u.h w 0 - Stationary.corr u.h w t) -
      ∫ x in (1:ℝ)..1+t, Q.extension.val x := by
  have E := back_read Q d.variation (t := 0) ⟨le_rfl,by norm_num⟩
  rw [neg_zero,add_zero,intervalIntegral.integral_same,add_zero] at E
  rw [pair_formula d ht,mul_sub,E,back_read Q d.variation ht]
  ring

omit S in
theorem pair_close {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.16) :
    |u.a*(delta u (pair u)).val t - (topPair t - topPair 0)| ≤ 1e-26 := by
  obtain ⟨w,Q⟩ := d.stationary
  rw [pair_read d Q ht,topPair,topPair,abs_le]
  have C := abs_le.mp (corr_factor Q (show t ≤ 1 by linarith only [ht.2]))
  have B := abs_le.mp (corr_factor Q (show (0:ℝ) ≤ 1 by norm_num))
  have J := abs_le.mp (right_primitive Q ht)
  constructor <;> linarith only [C,B,J]

omit S in
theorem joint_close {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.16) :
    |(-2*u.a)*(delta u (joint u)).val t - (topJoint t - topJoint 0)| ≤ 1e-26 := by
  obtain ⟨w,Q⟩ := d.stationary
  rw [joint_formula (extended d),pulse,W_ident d Q,pair_read d Q ht,topJoint,topJoint,abs_le]
  have C := abs_le.mp (corr_factor Q (show t ≤ 1 by linarith only [ht.2]))
  have B := abs_le.mp (corr_factor Q (show (0:ℝ) ≤ 1 by norm_num))
  have J := abs_le.mp (right_primitive Q ht)
  have V := abs_le.mp (left_factor Q ht)
  constructor <;> linarith only [C,B,J,V]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.back_read
#check @Reserve.pair_read
#check @Reserve.pair_close
#check @Reserve.joint_close
#print axioms Reserve.back_read
#print axioms Reserve.pair_read
#print axioms Reserve.pair_close
#print axioms Reserve.joint_close
