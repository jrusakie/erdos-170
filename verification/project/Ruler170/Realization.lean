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

def charge := read u.y (s.K s.signedExcess)
def paid := ∫ t, average s.μ u.y.val t ∂overflow s.μ s.b

theorem full :
    u.charge = u.terms.w (u.terms.residual flip interval s.KK) -
      2*u.terms.g (u.terms.residual flip interval s.KK) := by
  have L : flip interval = interval := by
    have e : (Neg.neg : ℝ → ℝ) ⁻¹' Icc (-1) 1 = Icc (-1) 1 := by
      ext t
      simp only [mem_preimage,mem_Icc]
      constructor <;> rintro ⟨l,h⟩ <;> constructor <;> linarith
    have eq := Measure.restrict_map (μ := (volume : Measure ℝ)) measurable_neg
      (measurableSet_Icc (a := (-1:ℝ)) (b := 1))
    rw [e,Measure.map_neg_eq_self] at eq
    rw [interval,reverse_lift]
    exact lift_eq eq.symm
  have E : flip (s.K s.signedExcess) = s.K s.signedExcess := by
    rw [Setting.K,commute,Setting.signedExcess,_root_.map_sub flip,reverse_lift,L,
      lift_eq (correlation_even s.μ)]
  rw [charge,u.residual,u.test,u.g_pair,u.read_y,E]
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

theorem charge_eq (hf : SparseRulers.Feasible s.μ) :
    u.charge = ∫ t, average s.μ u.y.val t ∂slack s.μ := by
  have h : s.signedExcess = lift (slack s.μ) := by
    rw [Setting.signedExcess,interval,← lift_eq (Ruler170.Dual.balance hf),lift_sum,
      @_root_.add_sub_cancel_right X _ _ _]
  rw [charge,h,Setting.K,move]

theorem pay (hf : SparseRulers.Feasible s.μ) : u.paid ≤ u.charge/2 := by
  rw [u.charge_eq hf]
  obtain ⟨hg,hi,hn,he⟩ := average_properties hf s.small u.multiplier
  exact half hf s.b_pos hg hi hn he

theorem upper (hf : SparseRulers.Feasible s.μ) :
    u.B + u.G + u.E + s.z^2/(2*s.m) ≤ s.J + s.J^2/(2*s.m) := by
  linarith only [u.identity,u.pay hf]

end Ruler170.Borel.Smoothed
#print axioms Ruler170.Borel.Smoothed.identity
#print axioms Ruler170.Borel.Smoothed.upper
