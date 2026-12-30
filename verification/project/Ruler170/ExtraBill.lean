module

public import Ruler170.ExtraPrice
import all Ruler170.DriftTransport

/-! Pago de la parte afín con una reserva fija de 0,014602. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Extra

variable {k : Tilt} {p : Profiles k} {u : Front} {A : Axes} {Z : Test}

def Paid (u : Front) (p : Profiles k) (leak : ℝ) :=
  ∃ (m : X) (c : ℝ), Charge p u.b m c ∧
    Lower u.shape u.A (u.linear k - m)
      (5.70 * fee u.V * u.V + leak + c^2/0.058408 - u.constant k)

theorem receipt (d : Domain (exactSource A Z) u) (v : u.V ∈ Ioc (0:ℝ) 0.00001622)
    (ev : p.Even) (L : Light k)
    (h : Shares.power (contours p u.b u.loL u.hiL) ≤ (Price.ell u.V)^2)
    (b : Price.minimum u.V u.β ≤ u.available k) :
    Paid u p (Price.leakage u.V) := by
  have q := Wide.charges d v.2 p ev L h
  have nl : 0 ≤ Price.ell u.V := by unfold Price.ell; split <;> positivity
  have E : Charge p u.b (u.ell k) (Price.ell u.V) :=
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

theorem covers {s : Setting} {w : Corners s} {leak : ℝ} (d : LocalBounds s.a s.b s.μ)
    (h : Paid (front s w) p leak) :
    let u := s.tests_core_five d k w
    5.70*s.fee*s.V + leak ≤ u.core + u.terms.ell + s.β^2*u.force + 0.014602*s.energy k := by
  obtain ⟨m,c,hc,hL⟩ := h
  have F : 5.70*s.fee*s.V + leak + c^2/0.058408 - (front s w).constant k ≤
      read (residual s) ((front s w).linear k - m) := Lower.bound (s := s) hL
  have H := (abs_le.mp (Charge.bound_five (p := p) d w hc)).1
  have E := square_price (a := 0.014602) (by norm_num) (s.norm_nonneg k) c
  rw [minus,Front.linear,add,add,scale,ell_eq_core_five s d k w,force_eq_core_five s d k w,
    show (front s w).β = s.β from rfl] at F
  dsimp only
  linarith only [F,H,E,core_eq_core_five s d k w]

end Extra

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Extra.receipt
#check @Extra.covers
#print axioms Extra.receipt
#print axioms Extra.covers
