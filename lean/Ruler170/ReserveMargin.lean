module

public import Ruler170.ReserveAverage

/-! Dos momentos del filtro bastan para dejar una reserva común en ambas bandas. -/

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

structure Budget (k : Tilt) (v : ℝ) : Prop where
  two : moment k ≤ (if short v then 12.2 else 11.4)*v
  four : mFour k.K ≤ 0.008*v

variable {k : Tilt} {v : ℝ}

theorem Budget.top (h : Budget k v) (p : 0 ≤ v) : moment k ≤ 12.2*v := by
  refine h.two.trans (mul_le_mul_of_nonneg_right ?_ p)
  split <;> norm_num

theorem Budget.scaled (h : Budget k v) (p : 0 ≤ v) (r : v ≤ 0.00001622) :
    Scaled k v :=
  scaled_of_ratio r (by linarith only [h.top p,p])

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem sumFour_le (r : u.V ≤ 0.00001622) (h : Budget k u.V) :
    sumFour u k ≤ 0.01538*u.V := by
  have P := law_pos d
  unfold sumFour
  linarith only [P,h.four,law_four d,h.top P,mul_le_mul_of_nonneg_right r (moment_nonneg k)]

theorem main_bound (k : Tilt) :
    2.1526*u.V - 0.15558*moment k - 0.54*mFour k.K -
      1.89*(12*u.V*moment k + 0.005*u.V) ≤ mainPart u k := by
  have e := joint_mean d k
  unfold sumFour at e
  rw [main_formula d]
  linarith only [e,pair_mean d k,law_four d]

theorem margin (r : u.V ≤ 0.00001622) (h : Budget k u.V) :
    (basic u.V + 0.086)*u.V ≤ mainPart u k := by
  have E := main_bound d k
  have j := h.two
  have e := mul_le_mul_of_nonneg_right r (moment_nonneg k)
  unfold basic
  split <;> rename_i z
  · rw [ite_eq_left z] at j
    linarith only [law_pos d,h.four,E,j,e]
  · rw [ite_eq_right z] at j
    linarith only [law_pos d,h.four,E,j,e]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.Budget.scaled
#check @Reserve.sumFour_le
#check @Reserve.main_bound
#check @Reserve.margin
#print axioms Reserve.Budget.scaled
#print axioms Reserve.sumFour_le
#print axioms Reserve.main_bound
#print axioms Reserve.margin
