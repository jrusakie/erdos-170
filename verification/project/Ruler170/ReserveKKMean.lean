module

public import Ruler170.ReserveKKPoint

/-! Promedio de las dos contribuciones contra los dos núcleos. -/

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


open Gap

def doublePrice (u : Front) (k : Tilt) := (1/2:ℝ) • (u.U k) + mean k.H (frontCost u)
def slackPrice (u : Front) (k : Tilt) := read (mean k.H (frontCost u)) (u.K u.S)

theorem free_cost (u : Front) (k : Tilt) :
    free u k = mainPart u k - slackPrice u k - u.A^2*read (doublePrice u k) u.KK := by
  rw [free_split,charged,cost_read,Front.P₁,Affine.add,Affine.scale,
    Front.KKterm,doublePrice,read_add,read_smul,slackPrice,frontCost]
  ring

theorem kk_read (u : Front) (f : Test) :
    read f u.KK = ∫ s, ∫ z, f.val (z-s) ∂u.law ∂u.law := rfl

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem tilt_le (k : Tilt) (x : ℝ) :
    (mean k.H (frontCost u)).val x ≤ 1.3*(mean k.K (frontCost u)).val x := by
  have E := positive_mean (frontCost u) k x
  rw [mean_apply k.K]
  simpa only [max_eq_left (cost_nonneg d _)] using E

theorem double_mean (k : Tilt) {t : ℝ} (ht : |t| ≤ 0.1) :
    (doublePrice u k).val t ≤ 9e7*mFour k.K*t^4 := by
  have A := mean_int k.K u.W t
  have B := mean_int k.K (frontCost u) t
  have C : (∫ s, (1/2:ℝ)*u.W.val (t-s) + 1.3*(frontCost u).val (t-s) ∂k.K) ≤
      ∫ s, 9e7*s^4*t^4 ∂k.K := by
    refine integral_mono_ae ((A.const_mul _).add (B.const_mul _)) (k_int _ (by fun_prop)) ?_
    filter_upwards [k.band] with s h
    change 1/2 * u.W.val (t-s) + _ ≤ _
    linarith only [double_point d (abs_le.mpr h) ht]
  rw [integral_add (A.const_mul _) (B.const_mul _),integral_const_mul,
    integral_const_mul,integral_mul_const,integral_const_mul] at C
  have T := tilt_le d k t
  rw [mean_apply k.K] at T
  rw [doublePrice,add_val,scale_val,Front.U,mean_apply k.K,mFour]
  linarith only [C,T]

theorem fourth_difference (x : ℝ) :
    (∫ z, (z-x)^4 ∂u.law) = x^4 + 12*u.V*x^2 + mFour u.law := by
  have E := tilted_quart d (-x) 0 1
  simp only [quart,zero_mul,zero_add,one_mul,← sub_eq_add_neg] at E
  rw [E]
  ring

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.free_cost
#check @Reserve.kk_read
#check @Reserve.tilt_le
#check @Reserve.double_mean
#check @Reserve.fourth_difference
#print axioms Reserve.free_cost
#print axioms Reserve.kk_read
#print axioms Reserve.tilt_le
#print axioms Reserve.double_mean
#print axioms Reserve.fourth_difference
