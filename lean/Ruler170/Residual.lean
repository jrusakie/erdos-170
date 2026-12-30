module

public import Ruler170.Setting

/-!
# The exact residual of the dual argument is the smoothed slack
-/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Borel.Setting
open Windows Reduction Ruler170.Dual

variable (s : Setting)

theorem kernel_front : s.A^2 • lift (kernel s.μ) = lift (correlation (front s.μ)) := by
  have E : lift (kernel s.μ) = (1/s.A^2) • lift (correlation (front s.μ)) :=
    scale _ (div_nonneg zero_le_one (sq_nonneg _))
  rw [E,smul_smul,mul_div_cancel₀ _ (pow_ne_zero 2 s.a_pos.ne'),one_smul]

theorem front_back :
    s.A • (s.T + flip s.T) = lift (Split.mixed s.μ) := by
  have E : s.A • s.T = lift (cross s.μ) :=
    (scale _ s.a_pos.le).symm.trans (lift_eq (Split.raw s.small))
  have D : lift (Split.mixed s.μ) = lift (cross s.μ) + lift ((cross s.μ).map Neg.neg) :=
    lift_sum _ _
  rw [smul_add,← flip.map_smul,E,reverse_lift,D]

theorem tail_squared :
    corr s.T s.T = s.K (lift (correlation (back s.μ))) := by
  rw [T,diagonal,K,smooth_lift]
  exact lift_eq (Split.swap_normalized s.small)

theorem balance :
    lift (slack s.μ) + interval =
      lift (correlation (front s.μ)) + lift (Split.mixed s.μ) + lift (correlation (back s.μ)) := by
  have e := lift_eq ((Ruler170.Dual.balance s.feasible).trans (Split.expand s.feasible))
  rw [lift_sum,lift_sum,lift_sum] at e
  exact e

theorem residual :
    corr s.T s.T + s.A • s.K (s.T + flip s.T) + s.A^2 • s.KK - s.K interval =
      s.K (lift (slack s.μ)) := by
  have H := congrArg s.K s.balance
  rw [s.K.map_add,s.K.map_add,s.K.map_add] at H
  rw [tail_squared,KK,← s.K.map_smul,← s.K.map_smul,front_back,kernel_front]
  have e : s.K (lift (slack s.μ)) = s.K (lift (correlation (front s.μ))) +
      s.K (lift (Split.mixed s.μ)) + s.K (lift (correlation (back s.μ))) - s.K interval :=
    (@eq_sub_iff_add_eq X _ _ _ _).mpr H
  rw [e]
  ac_rfl

end Ruler170.Borel.Setting
#print axioms Ruler170.Borel.Setting.residual
