module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

/-!
# The angular hypothesis for the difference-basis objection

A single rational argument of sinc suffices to check (3.2).
-/
@[expose] public section
open Real Set
namespace Ruler170.Example

def BestAngle (θ : ℝ) : Prop :=
  θ ∈ Icc π (3*π/2) ∧ ∀ x : ℝ, sinc θ ≤ sinc x

theorem best_exists : ∃ θ, BestAngle θ := by
  have hp := Real.pi_pos
  obtain ⟨θ,hθ,hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show π ≤ 3*π/2 by linarith)) continuous_sinc.continuousOn
  have hend : sinc θ ≤ -1/(3*π/2) := by
    have hh := hm (right_mem_Icc.mpr (by linarith : π ≤ 3*π/2))
    change sinc θ ≤ sinc (3*π/2) at hh
    have he : sin (3*π/2) = -1 := by
      rw [show 3*π/2=π/2+π by ring,sin_add_pi,sin_pi_div_two]
    rwa [sinc_of_ne_zero (show 3*π/2 ≠ 0 by positivity),he] at hh
  have pos (x : ℝ) (hx : 0 ≤ x) : sinc θ ≤ sinc x := by
    rcases le_total π x with h|h
    · rcases le_total x (3*π/2) with h'|h'
      · exact hm (show x ∈ Icc π (3*π/2) from ⟨h,h'⟩)
      have hxp := hp.trans_le h
      rw [sinc_of_ne_zero hxp.ne']
      apply hend.trans
      rw [div_le_div_iff₀ (by positivity) hxp]
      nlinarith only [h',mul_le_mul_of_nonneg_right (neg_one_le_sin x) (show 0 ≤ 3*π/2 by positivity)]
    · have hneg : sinc θ ≤ 0 := hend.trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
      apply hneg.trans
      rcases eq_or_lt_of_le hx with e|e
      · rw [←e,sinc_zero]; norm_num
      rw [sinc_of_ne_zero e.ne']
      exact div_nonneg (sin_nonneg_of_mem_Icc ⟨hx,h⟩) hx
  refine ⟨θ,hθ,fun x ↦ ?_⟩
  rcases le_total 0 x with h|h
  · exact pos x h
  · simpa only [sinc_neg] using pos (-x) (neg_nonneg.mpr h)

theorem sample_sinc : (4344:ℝ)/10000 < -2*sinc (9/2) := by
  let d := 3*π/2-9/2
  have e : sin (9/2) = -cos d := by
    rw [show (9:ℝ)/2 = (π/2-d)+π by unfold d;ring,sin_add_pi,sin_pi_div_two_sub]
  have hu : d < 2124/10000 := by unfold d; linarith [pi_lt_d4]
  have hl : 0 < d := by unfold d; linarith [pi_gt_d2]
  rw [sinc_of_ne_zero (by norm_num : (9:ℝ)/2 ≠ 0),e]
  nlinarith only [Real.one_sub_sq_div_two_le_cos (x:=d),mul_self_lt_mul_self hl.le hu]

theorem angle_margin {θ : ℝ} (hθ : BestAngle θ) :
    (100026821798281:ℝ)/40960000000000 < 2-2*sin θ/θ+77/10000 := by
  have h := Real.pi_pos.trans_le hθ.1.1
  have hh := hθ.2 (9/2)
  rw [sinc_of_ne_zero h.ne'] at hh
  rw [mul_div_assoc]
  linarith only [hh,sample_sinc]

theorem parameter_ranges :
    let S := (100026821798281:ℝ)/40960000000000
    let α := S - 2 - 77/10000
    let β := Real.sqrt ((S-2)/S)
    426768/1000000 < α ∧ α < 434468/1000000 ∧
    422451/1000000 < β ∧ β < 425506/1000000 := by
  dsimp only
  refine ⟨by norm_num,by norm_num,?_,?_⟩
  · apply (Real.lt_sqrt (by norm_num)).mpr
    norm_num
  · rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
end Ruler170.Example
#print axioms Ruler170.Example.best_exists
#print axioms Ruler170.Example.angle_margin
