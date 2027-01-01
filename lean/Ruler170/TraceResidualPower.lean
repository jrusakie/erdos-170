module

public import Ruler170.TraceAdjointTail
public import Ruler170.BarrierJoin
public import Ruler170.BarrierLow
public import Ruler170.BarrierHigh

/-!
# The two envelope integrals for every selected solution and variation

The fixed rows are used only on the common support. On the extra
strip at the left endpoint we use its actual length and a uniform bound.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval
noncomputable section

namespace Ruler170.Barrier
open Ruler170.Stationary

theorem square_error {x y : ℝ} (m : |x| ≤ 4) (e : |x-y| ≤ 1e-20) :
    x^2 ≤ y^2 + 1e-12 := by
  have P : |x+y| ≤ 9 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp m,abs_le.mp e]
  have C := mul_le_mul e P (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at C
  linarith only [C.2]

theorem factor_near {b : ℝ} (d : b₀-b ≤ 2.36e-39) :
    factor b b₀ ≤ 1.000000001 := by
  have H := Real.add_one_le_exp (-(4*(b₀-b)))
  rw [exp_neg,le_inv_comm₀ (by linarith only [d]) (exp_pos _)] at H
  exact H.trans ((inv_le_iff_one_le_mul₀ (by linarith only [d])).mpr (by linarith only [d]))

end Ruler170.Barrier

namespace Ruler170.Stationary.Solution
open Ruler170.Borel Ruler170.Barrier Ruler170.Enclose
variable {a b : ℝ} {h w p : ℝ → ℝ} (S : Solution a b h w) (P : Variation a b h p)
include S P

theorem profile_box {r : ℝ} (e : |r| ≤ 0.01) (t : ℝ) :
    |h t+r*p t| ≤ 2 ∧ |1/0.621922-(h t+r*p t)| ≤ 4 := by
  have Q : |r*p t| ≤ 0.01*5.284 := by
    rw [abs_mul]
    exact mul_le_mul e (S.p_top P t) (abs_nonneg _) (by norm_num)
  have L : |h t+r*p t| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [S.1.nonneg t,S.h_top t,abs_le.mp Q]
  exact ⟨L,by rw [abs_le]; constructor <;> linarith only [abs_le.mp L]⟩

theorem envelope_bound {r : ℝ} (e : |r| ≤ 0.01) {t : ℝ} (ht : t ≤ 1) :
    ‖envelope b h p r t‖ ≤ 100 := by
  have W := weight_pos b t
  have U : Borel.weight b t ≤ 0.055*81 := by
    unfold Borel.weight
    have H := Wirtinger.Trace.exp_bound (show 4*(t-b) ≤ 4 by linarith only [ht,S.1.start_pos])
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans H) (by norm_num)
  obtain ⟨l,u⟩ := S.profile_box P e t
  have C : Borel.ceiling (h t+r*p t) ≤ 16 := by
    unfold Borel.ceiling
    apply max_le
    · rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) l 2).trans (by norm_num)
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) u 2).trans (by norm_num)
  have Z : 0 ≤ Borel.ceiling (h t+r*p t) := (sq_nonneg _).trans (le_max_left ..)
  rw [envelope,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg W.le Z)]
  exact (mul_le_mul U C Z (by norm_num)).trans (by norm_num)

theorem envelope_int {r : ℝ} (e : |r| ≤ 0.01) :
    IntegrableOn (envelope b h p r) (Icc b 1) := by
  have M := S.1.measurable
  have N := P.piece.meas
  have E : Measurable (envelope b h p r) := by
    unfold envelope Borel.weight Borel.ceiling
    fun_prop
  refine Integrable.mono' (integrableOn_const (C := (100:ℝ)) isCompact_Icc.measure_ne_top)
    E.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact S.envelope_bound P e ht.2

theorem profile_error {r : ℝ} (e : |r| ≤ 0.01) {t : ℝ} (ht : t ∈ Icc b₀ 1) :
    |(h t+r*p t)-(forward.val t+r*slope.val t)| ≤ 1e-20 := by
  have L := (sub_pos.mp (verified_residuals.narrow.toTables.arc.locate S).2.2.1).le
  have Q := S.p_close P t ⟨L.trans ht.1,ht.2⟩
  rw [max_eq_right ht.1] at Q
  rw [seed_eq,add_sub_add_comm,← mul_sub]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  exact (add_le_add (S.primal_close t) (mul_le_mul e Q (abs_nonneg _) (by norm_num))).trans
    (by norm_num)

theorem envelope_control {r : ℤ} (e : |ratio r| ≤ 0.01) :
    Controlled b r (envelope b h p (ratio r)) := by
  have L := (sub_pos.mp (verified_residuals.narrow.toTables.arc.locate S).2.2.1).le
  refine ⟨(S.envelope_int P e).mono_set (Icc_subset_Icc_left L),fun t ht ↦ ?_⟩
  obtain ⟨m,n⟩ := S.profile_box P e t
  have H := S.profile_error P e ht
  have G := square_error (m.trans (by norm_num)) H
  have R := square_error (y := 1/0.621922-(forward.val t+ratio r*slope.val t)) n
    (by rw [sub_sub_sub_cancel_left,abs_sub_comm]; exact H)
  unfold envelope Borel.weight Borel.ceiling Barrier.factor Barrier.major
  rw [mul_comm (0.055:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  dsimp only
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 0.055)]
  exact max_le_max (mul_le_mul_of_nonneg_left G (by norm_num))
    (mul_le_mul_of_nonneg_left R (by norm_num))

theorem envelope_cost {r : ℤ} (e : |ratio r| ≤ 0.01) {rows : List (List Part)}
    (ok : accepted r rows = true) :
    (∫ t in Icc b 1, envelope b h p (ratio r) t) ≤ 0.8827797 := by
  have D := (verified_residuals.narrow.toTables.arc.locate S).2.2
  have L := (sub_pos.mp D.1).le
  have R := axis_one centre_mem
  have I := S.envelope_int P e
  have E := S.envelope_control P e
  have J := I.mono_set (Icc_subset_Icc_right R : Icc b b₀ ⊆ Icc b 1)
  have C := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := Icc b b₀) isCompact_Icc.measure_lt_top
    (fun t ht ↦ S.envelope_bound P e (ht.2.trans R))
  rw [Real.norm_eq_abs,volume_real_Icc_of_le L] at C
  have V := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le L).mpr J)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le R).mpr E.integrable)
  rw [intervalIntegral.integral_of_le L,intervalIntegral.integral_of_le R,
    intervalIntegral.integral_of_le (L.trans R)] at V
  simp only [← integral_Icc_eq_integral_Ioc] at V
  linarith only [V,(abs_le.mp C).2,E.cost ok, D.2.1,factor_near D.2.1.le]

theorem residual_tests : ResidualTests b h p := by
  intro r hr
  simp only [mem_insert_iff,mem_singleton_iff] at hr
  rcases hr with rfl|rfl
  · rw [show (-0.004679:ℝ) = ratio (-4679) by norm_num [ratio] ]
    have e : |ratio (-4679)| ≤ 0.01 := by norm_num [ratio]
    exact ⟨S.envelope_int P e,S.envelope_cost P e low_ok⟩
  rw [show (0.006212:ℝ) = ratio 6212 by norm_num [ratio] ]
  have e : |ratio 6212| ≤ 0.01 := by norm_num [ratio]
  exact ⟨S.envelope_int P e,S.envelope_cost P e high_ok⟩

end Ruler170.Stationary.Solution
open Ruler170.Stationary.Solution
#check @residual_tests
#print axioms envelope_control
#print axioms envelope_cost
#print axioms residual_tests
