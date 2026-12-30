module

public import Ruler170.FilterVariation

/-! Reducción de los tres precios del filtro a momentos absolutos de orden a lo sumo dos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Filtration
open Wide.Kink




def basicFee (x y z : ℝ) :=
  0.0005177*x + (0.0115*100/18 + 5.91*0.0575)*y + (5.91*100/23 + 23.5)*z

def nearFee (x y : ℝ) := 0.385*x + 9.5*y
def lateFee (x y : ℝ) := 0.62*x + 7*y

structure Prices (n : Pair) : Prop where
  basic : ∑ i, basicFee (size (n i)) (firstAbs (n i)) (secondAbs (n i)) ^ 2 ≤ 0.00922^2
  near : ∑ i, nearFee (size (n i)) (firstAbs (n i)) ^ 2 ≤ 0.239
  late : ∑ i, lateFee (size (n i)) (firstAbs (n i)) ^ 2 ≤ 0.54

namespace Shape
variable {f : ℝ → ℝ} (s : Shape f)

theorem basic_cost : Smooth.duty s.factor = basicFee (size f) (firstAbs f) (secondAbs f) := by
  rw [Smooth.duty,s.charge (by unfold Smooth.bill; fun_prop)]
  rw [basicFee,← s.fees]
  apply integral_congr_ae
  filter_upwards with x
  unfold Smooth.bill
  ring

theorem near_cost : NearPrice.debit 0 s.factor = nearFee (size f) (firstAbs f) := by
  have E : NearPrice.pay 0 = fun x ↦ 0.385 + 9.5*|x| + 0*x^2 := by
    funext x
    rw [NearPrice.pay,NearPrice.quota,ite_eq_left (by norm_num)]
    ring
  rw [NearPrice.debit,E,s.charge (by fun_prop),s.fees,nearFee,zero_mul,add_zero]

theorem late_cost : NearPrice.debit 1 s.factor = lateFee (size f) (firstAbs f) := by
  have E : NearPrice.pay 1 = fun x ↦ 0.62 + 7*|x| + 0*x^2 := by
    funext x
    rw [NearPrice.pay,NearPrice.quota,ite_eq_right (by norm_num)]
    ring
  rw [NearPrice.debit,E,s.charge (by fun_prop),s.fees,lateFee,zero_mul,add_zero]

end Shape

namespace Valid
variable {n : Pair} (s : Valid n)

theorem light (h : Prices n) : Smooth.LightProfile s.profiles ∧ NearPrice.LightPair s.profiles := by
  refine ⟨?_,?_,?_⟩
  · change ∑ i, Smooth.duty (s.shape i).factor ^ 2 ≤ _
    simp only [Shape.basic_cost]
    exact h.basic.trans_eq (by norm_num)
  · change ∑ i, NearPrice.debit 0 (s.shape i).factor ^ 2 ≤ _
    simp only [Shape.near_cost]
    exact h.near
  change ∑ i, NearPrice.debit 1 (s.shape i).factor ^ 2 ≤ _
  simp only [Shape.late_cost]
  exact h.late

end Valid

end Filtration

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Filtration.Shape.basic_cost
#check @Filtration.Shape.near_cost
#check @Filtration.Shape.late_cost
#check @Filtration.Valid.light
#print axioms Filtration.Shape.basic_cost
#print axioms Filtration.Shape.near_cost
#print axioms Filtration.Shape.late_cost
#print axioms Filtration.Valid.light
