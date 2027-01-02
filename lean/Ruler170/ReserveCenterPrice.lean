module

public import Ruler170.ReserveCenterError

/-! Promedio de las combinaciones con el error de anclaje en cada una. -/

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

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem solo_bounds (k : Tilt) :
    (22.5*moment k - 40*mFour k.K - 6.4e-8)/2 ≤ (∫ s, (solo u).val s ∂k.K) ∧
    (∫ s, (solo u).val s ∂k.K) ≤ (22.58*moment k + 6.4e-8)/2 := by
  have E (t : ℝ) (h : t ∈ Icc (0:ℝ) 0.11) :=
    abs_le.mp (center_error d (t := t) ⟨h.1,by linarith only [h.2]⟩).1
  constructor
  · have L := solo_price k (f := -solo u) (a := -22.5) (b := 40) (c := 6.4e-8) (by
      intro t ht
      change -(solo u).val t + -(solo u).val (-t) ≤ _
      unfold quart
      linarith only [SL.bill ht,(E t ht).1])
    change (∫ s, -(solo u).val s ∂k.K) ≤ _ at L
    rw [integral_neg] at L
    linarith only [L]
  simpa only [zero_mul,add_zero] using solo_price k (f := solo u) (a := 22.58)
    (b := 0) (c := 6.4e-8) (by
      intro t ht
      unfold quart
      linarith only [SU.bill ht,(E t ht).2])

theorem together_bounds (k : Tilt) :
    (-14.51*(moment k + 2*u.V) - 6.5e-8)/2 ≤
      (∫ s, ∫ z, (together u).val (z+s) ∂u.law ∂k.K) ∧
    (∫ s, ∫ z, (together u).val (z+s) ∂u.law ∂k.K) ≤
      (-14.4*(moment k + 2*u.V) + 32*sumFour u k + 6.5e-8)/2 := by
  constructor
  · have L := together_price d k (f := -together u) (a := 14.51) (b := 0) (c := 6.5e-8) (by
      intro t ht
      change -(together u).val t + -(together u).val (-t) ≤ _
      unfold quart
      linarith only [TU.bill ht,(abs_le.mp (center_error d ht).2).1])
    change (∫ s, ∫ z, -(together u).val (z+s) ∂u.law ∂k.K) ≤ _ at L
    simp only [integral_neg] at L
    linarith only [L]
  apply together_price d k
  intro t ht
  unfold quart
  linarith only [TL.bill ht,(abs_le.mp (center_error d ht).2).2]

theorem center_price {k : Tilt} (r : u.V ≤ 0.00001622) (h : Budget k u.V) (w : ¬ short u.V) :
    3.995*moment k - 17.56*u.V ≤ smoothPart u k + read (u.r k) Borel.origin ∧
    smoothPart u k + read (u.r k) Borel.origin ≤ 4.09*moment k - 11.27*u.V := by
  have X : 2.24e-8 ≤ u.V := by
    unfold short Assembly.cut at w
    linarith only [w]
  rw [separate d]
  obtain ⟨a,b⟩ := solo_bounds d k
  obtain ⟨e,f⟩ := together_bounds d k
  constructor
  · linarith only [a,e,h.four,X]
  linarith only [b,f,sumFour_le d r h,X]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.solo_bounds
#check @Reserve.together_bounds
#check @Reserve.center_price
#print axioms Reserve.solo_bounds
#print axioms Reserve.together_bounds
#print axioms Reserve.center_price
