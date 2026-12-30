module

public import Ruler170.PriceResponse
public import Ruler170.PriceScan

/-! Los tres trenes que corresponden a los términos no promediados de la fuerza. -/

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

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary Ruler170.Jets.Ranges

theorem eta_eq (u : Front) (t : ℝ) :
    u.eta.val t = Stationary.corr u.p u.p t := by
  rw [Front.eta,← right_read,reverse_read,Front.P,signed_read,Stationary.corr]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change u.p x * (mirrorAt t u.pT).val (-x) = u.p x * u.p (x+t)
  rw [mirrorAt_apply,sub_neg_eq_add,add_comm t]
  rfl

theorem both_eq (u : Front) (l : 0.16019 ≤ u.b) (y : ℝ → ℝ)
    (hy : ∀ x ≤ 1, u.Y.val x = y x) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1.11) :
    (Borel.both u.P u.Y).val t = Stationary.corr y u.p t + Jets.conv y u.p t := by
  have P : u.P = signed u.pT.val u.slope.integrable := rfl
  rw [Borel.both,add_val,P,← first_at u.Y u.pT u.slope.integrable,
    ← second_at u.Y u.pT u.slope.integrable,Stationary.corr,Jets.conv,dot,dot]
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change u.Y.val x * u.p (x - -t) = y x * u.p (x+t)
    rw [sub_neg_eq_add]
    rcases le_or_gt x 1 with h|h
    · rw [hy x h]
    rw [u.slope.off _ (fun H ↦ (by linarith only [ht.1,h,H.2] : False)),mul_zero,mul_zero]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [mirrorAt_apply]
  change u.Y.val x * u.p (t-x) = y x * u.p (t-x)
  rcases le_or_gt x 1 with h|h
  · rw [hy x h]
  rw [u.slope.off _ (fun H ↦ (by linarith only [ht.2,h,l,H.1] : False)),mul_zero,mul_zero]

def sample (U : Jets.Track) (x : ℝ) := Jets.read U.seq x / (10:ℝ)^180

theorem auto_sample (t : ℝ) :
    sample autoT (1+t) = Gap.approx true slope slope (1+t) := by
  rw [Gap.approx,Gap.operation,Jets.pNeg_eq,Jets.pPos_eq,Jets.evalT,
    show ((Jets.S*Jets.S:ℤ):ℝ) = 10^180 by norm_num [Jets.S]]
  rfl

theorem tail_sample (t : ℝ) :
    sample tailT t = Gap.approx false yData slope t := by
  rw [Gap.approx,Gap.operation,Jets.yPos_eq,Jets.pPos_eq,Jets.evalT,
    show ((Jets.S*Jets.S:ℤ):ℝ) = 10^180 by norm_num [Jets.S]]
  rfl

theorem cross_sample (t : ℝ) :
    sample crossT (1+t) = Gap.approx true yData slope (1+t) + Gap.approx false yData slope t := by
  rw [← tail_sample,Gap.approx,Gap.operation,Jets.yNeg_eq,Jets.pPos_eq,Jets.evalT,
    show ((Jets.S*Jets.S:ℤ):ℝ) = 10^180 by norm_num [Jets.S]]
  change Jets.read (Jets.mix Jets.yNeg Jets.pPos ++ Jets.shift B tailT.seq) (1+t) / (10:ℝ)^180 = _
  rw [Jets.read_add,Jets.read_shift,edge_end,add_sub_cancel_left,add_div]
  rfl

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.eta_eq
#check @Wide.both_eq
#check @Wide.auto_sample
#check @Wide.tail_sample
#check @Wide.cross_sample
#print axioms Wide.eta_eq
#print axioms Wide.both_eq
#print axioms Wide.auto_sample
#print axioms Wide.tail_sample
#print axioms Wide.cross_sample
