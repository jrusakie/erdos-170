module

public import Ruler170.Model

/-!
# The identity and payment on the actual measures

The two response summands are used together, before their further analytic
split. This proof includes the contribution at zero in the full slack.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Borel.Smoothed
open Ruler170.Dual Identity Identity.Terms

variable {s : Setting} (u : Smoothed s)

def charge := ∫ t, average s.μ u.y.val t ∂slack s.μ
def paid := ∫ t, average s.μ u.y.val t ∂overflow s.μ s.b

theorem full :
    u.charge = u.terms.w (u.terms.residual flip interval s.KK) -
      2*u.terms.g (u.terms.residual flip interval s.KK) := by
  have E : flip (s.K (lift (slack s.μ))) = s.K (lift (slack s.μ)) := by
    rw [Setting.K,commute,reverse_lift]
    exact congrArg (smooth s.μ) (lift_eq (slack_even s.feasible))
  rw [charge,← move,← show s.K = smooth s.μ from rfl, u.residual,u.test,u.g_pair,u.read_y,E]
  ring

theorem payment : u.paid = u.terms.payment := by
  have z : flip (s.K s.E) = s.K (flip s.E) := commute _ _
  have E : s.A • s.E = lift (overflow s.μ s.b) := by
    rw [Setting.E,smul_smul,mul_div_cancel₀ _ s.a_pos.ne',one_smul]
  have F : read u.g (s.K (flip s.E)) = 0 := by rw [← u.read_g,u.negative_E]
  rw [paid,← move,← show s.K = smooth s.μ from rfl,← E,s.K.map_smul,(read u.y).map_smul,
    smul_eq_mul,u.read_y,z,F,sub_zero,Terms.payment,u.atom,u.w₂,u.g_pair]
  rfl

def B := u.terms.cluster (u.terms.TW flip interval s.S) (u.terms.KK s.KK)
  u.terms.response 0 + s.v^2/(2*s.m)
def G := u.terms.gapForm
def E := u.terms.excessForm + s.z/s.m*s.v

theorem realizes :
    u.terms.Realizes flip interval s.S s.KK s.J s.m s.z u.charge u.paid u.B u.G u.E
      s.v u.terms.response 0 := by
  refine ⟨origin_left,origin_right,u.reference,rfl,?_,?_,u.q_even,?_,
    u.negative_h,u.reverse,?_,u.excess_gap,add_zero _,u.derivative,s.mass,
    u.full,u.payment,rfl,rfl,rfl⟩
  · rw [u.atom]
    rfl
  · intro x
    rw [u.test]
    rfl
  · intro x y
    rw [u.test]
    rfl
  · rw [u.measure]
    exact u.clipped_gap

theorem decomposition :
    Decomposition s.a s.β s.γ s.J s.m s.z u.charge u.paid u.B u.G u.E :=
  ⟨X,inferInstance,inferInstance,u.terms,flip,interval,s.S,s.KK,s.v,
    u.terms.response,0,rfl,rfl,rfl,u.realizes⟩

theorem identity :
    u.B + u.G + u.E + s.z^2/(2*s.m) = s.J + s.J^2/(2*s.m) - u.charge/2 + u.paid :=
  Identity.assemble u.decomposition

theorem pay : u.paid ≤ u.charge/2 := by
  obtain ⟨hg,hi,hn,he⟩ := average_properties s.feasible s.small u.multiplier
  exact half s.feasible s.b_pos hg hi hn he

theorem upper :
    u.B + u.G + u.E + s.z^2/(2*s.m) ≤ s.J + s.J^2/(2*s.m) := by
  linarith only [u.identity,u.pay]

end Ruler170.Borel.Smoothed
#print axioms Ruler170.Borel.Smoothed.identity
#print axioms Ruler170.Borel.Smoothed.upper
