module

public import Ruler170.GapTest

/-!
# An exact single-point expression for the paid excess block

The last application of g charges each pair at its smaller argument.
The whole excess and its part in [0.2,1] receive different prices.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Borel.Smoothed
open Ruler170.Dual Identity Identity.Terms
variable {s : Setting} (u : Smoothed s)

def firstTest : Test := u.rr + s.a • u.W - s.β • (u.rp - both s.H u.Y) +
  s.β^2 • both s.P u.Y

def crossTest : Test := s.β • both s.R u.Y - u.rd + both s.U u.L

def excessTest : Test :=
  u.firstTest + u.crossTest + (right s.G u.g - right s.G u.W) -
    (1/2:ℝ) • right s.E u.W + slice s.E u.g + fixed (s.v/s.m)

theorem read_C : read u.firstTest s.E = u.terms.C := by
  rw [firstTest,C]
  have W : u.terms.N u.terms.o u.terms.e = read u.W s.E :=
    congrArg (fun F : X →ₗ[ℝ] ℝ ↦ F s.E) u.test
  rw [W]
  simp only [read_add,read_sub,read_smul,u.read_rr,u.read_rp,read_both]
  rfl

theorem read_Cf : read u.crossTest s.E = u.terms.Cf := by
  rw [crossTest,Cf,u.measure,read_add,read_sub,read_smul,read_both,read_both,read_rd]
  rw [sub_eq_neg_add]
  rfl

theorem read_CG : read (right s.G u.g - right s.G u.W) s.E = u.terms.CG := by
  rw [CG,u.g_pair,read_sub,read_right,read_right]
  rfl

theorem excess_read : read u.excessTest s.E = u.E := by
  rw [E,excessForm,u.g_pair,excessTest,read_add,read_add,read_sub,read_add,
    read_add,read_C,read_Cf,read_CG,read_smul,read_right,read_left,read_fixed,s.total_E]
  change u.terms.C + u.terms.Cf + u.terms.CG - 1/2 * u.terms.N u.terms.e u.terms.e +
    read u.g (u.terms.c u.terms.e u.terms.e) + s.v/s.m*s.z = _
  ring

theorem excess_integral :
    (∫ t, u.excessTest.val t ∂overflow s.μ s.b) = s.A*u.E := by
  rw [← excess_read,Setting.E,(read _).map_smul,smul_eq_mul,← mul_assoc,
    mul_div_cancel₀ _ s.a_pos.ne',one_mul]
  rfl

def fee (t : ℝ) := 0.726 + (Icc (0.20:ℝ) 1).indicator (fun _ ↦ (2.53:ℝ)) t

theorem fee_int (ν : Measure ℝ) [IsFiniteMeasure ν] : Integrable fee ν :=
  (integrable_const _).add ((integrable_const _).indicator measurableSet_Icc)

theorem fee_bound {ν : Measure ℝ} [IsFiniteMeasure ν] {a : ℝ} (ha : 0 < a)
    (hu : ν.real univ / a ≤ 0.00059053)
    (hl : ν.real (Icc 0.20 1) / a ≤ 0.00024125) :
    (∫ t, fee t ∂ν) ≤ a*0.00107 := by
  unfold fee
  rw [integral_add (integrable_const _) ((integrable_const _).indicator measurableSet_Icc),
    integral_const,smul_eq_mul,integral_indicator_const _ measurableSet_Icc,smul_eq_mul]
  linarith only [ha,(div_le_iff₀ ha).mp hu,(div_le_iff₀ ha).mp hl]

end Ruler170.Borel.Smoothed
#print axioms Ruler170.Borel.Smoothed.excess_integral
#print axioms Ruler170.Borel.Smoothed.fee_bound
