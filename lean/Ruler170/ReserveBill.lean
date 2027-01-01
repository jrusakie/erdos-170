module

public import Ruler170.ReserveCost
import all Ruler170.DriftTransport

/-! Pago de la reserva usando la cota pequeña de traslación en toda la franja correspondiente. -/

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


variable {k : Tilt} {p : Profiles k} {u : Front} {A : Axes} {Z : Test}

theorem fund (d : Domain (exactSource A Z) u) (h : u.V ≤ 0.00001622)
    (p : Profiles k) (v : p.Even) (L : Light k) :
    Shares.power (contours p u.b u.loL u.hiL) ≤ (rootRate u.V)^2 := by
  unfold rootRate
  by_cases a : short u.V
  · rw [ite_eq_left a]
    have n := Gap.law_pos d
    have r : u.V ≤ 2.25e-8 := le_trans a (by norm_num [Assembly.cut])
    have m : √(2*u.V) ≤ 0.000213 := sqrt_le_iff.mpr ⟨by norm_num,by linarith only [r]⟩
    rw [mul_pow,sq_sqrt n]
    linarith only [Shift.price d p v L, mul_le_mul_of_nonneg_right r n,
      mul_le_mul_of_nonneg_right m n,n]
  rw [ite_eq_right a]
  have z : ¬u.V ≤ Assembly.cut 20000 :=
    fun ht ↦ a (ht.trans Assembly.endpoints.2.2.2.1.le)
  simpa only [Price.ell,ite_eq_right z] using Shift.ell d h p v L

theorem receipt (d : Domain (exactSource A Z) u) (v : u.V ∈ Ioc (0:ℝ) 0.00001622)
    (ev : p.Even) (L : Light k)
    (b : tariff u.V u.β ≤ u.available k) :
    Extra.Paid u p (0.1*u.V) := by
  have q := Wide.charges d v.2 p ev L (fund d v.2 p ev L)
  have nl : 0 ≤ rootRate u.V := by unfold rootRate; split <;> positivity
  have E : Charge p u.b (u.ell k) (rootRate u.V) :=
    .basic nl (Or.inr ⟨u.pairL,(u.ell_eq k d.even d.mass).symm,q.ell⟩)
  have C : Charge p u.b (u.pairA.charge u.b k) 0.095 :=
    .basic (by norm_num) (Or.inr ⟨u.pairA,rfl,q.center⟩)
  have F : Charge p u.b (u.force k) 30 :=
    .basic (by norm_num) (Or.inr ⟨u.pairF,(u.force_eq k d.even).symm,q.force⟩)
  have M := (E.plus (C.mul u.β)).plus (F.mul (u.β^2))
  rw [abs_of_nonneg (sq_nonneg u.β)] at M
  refine ⟨_,_,M,?_⟩
  have eq : u.linear k - (u.ell k + u.β • u.pairA.charge u.b k + u.β^2 • u.force k) =
      u.debt k := by unfold Front.linear Front.debt; abel
  rw [eq,lower_iff (show 0 < u.A from lt_of_lt_of_le (by norm_num) d.A.1)]
  have l := (pay v (β := u.β) (abs_le.mpr ⟨by linarith only [d.limits.1],d.limits.2⟩)).trans b
  unfold Front.available at l
  linarith only [l]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.fund
#check @Reserve.receipt
#print axioms Reserve.fund
#print axioms Reserve.receipt
