module

public import Ruler170.SpillInteraction

/-! Precio suficiente con dos coeficientes elegidos sobre los ejes ya certificados. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes

/-- Norma cuadrática restante y penalización de las dos direcciones. -/
def trial (L : Signals) (x y : Fin 2 → ℝ) (w d : ℝ) : ℝ :=
  ∑ i, (Spectral.weight (L i - x i • chosen.u - y i • chosen.v) +
    d/w * ((x i)^2 / 0.3 + (y i)^2 / 0.05))

theorem trial_price {L : Signals} (h : Shares.Valid L) (x y : Fin 2 → ℝ)
    {r : ℝ} (hr : 0 < r) :
    4*r*(charge r hr).price chosen L ≤ trial L x y 1 r := by
  rw [Share.price,Finset.mul_sum,trial]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have e := (charge r hr).cost_trial chosen (by norm_num [charge]) (by norm_num [charge])
    (h i) (x i) (y i)
  apply (mul_le_mul_of_nonneg_left e (show 0 ≤ 4*r by positivity)).trans_eq
  dsimp only [charge]
  field_simp
  ring

theorem of_trial {L : Signals} (h : Shares.Valid L) (x y : Fin 2 → ℝ)
    {t w d n : ℝ} (m : Margin t w d) (le : trial L x y w d ≤ 4*d*n) :
    ∃ (r : ℝ) (hr : 0 < r), toll t*r + tariff t ≤ toll t*0.01001 ∧
      (charge r hr).price chosen L ≤ toll t*n := by
  have pos := m.wpos.trans_le m.weight
  let r := d/toll t
  have hr : 0 < r := div_pos m.dpos pos
  have eq : toll t * r = d := mul_div_cancel₀ _ pos.ne'
  refine ⟨r,hr,by rw [eq]; exact m.budget,?_⟩
  have R : r/1 ≤ d/w := by
    rw [div_one]
    exact div_le_div_of_nonneg_left m.dpos.le m.wpos m.weight
  have l : trial L x y 1 r ≤ trial L x y w d := by
    apply Finset.sum_le_sum
    intro i _
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right R (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < 4*r by positivity)
  apply ((trial_price h x y hr).trans (l.trans le)).trans_eq
  rw [← eq]
  ring

def Reduced (u : Front) {k : Tilt} (p : Profiles k) (t : ℝ) : Prop :=
  ∃ (c : Test) (x y : Fin 2 → ℝ), Allowed u.b k c ∧
    trial (curve u p t c) x y (tier t).1 (tier t).2 ≤
      4*(tier t).2*floorAt u k t 0.00538 c

theorem Reduced.point {u : Front} {A : Axes} {Z : Test} {k : Tilt} {p : Profiles k}
    (d : Domain (exactSource A Z) u) {t : ℝ} (ht : t ∈ Icc u.b 1)
    (q : Reduced u p t) : Point u p chosen t := by
  obtain ⟨c,x,y,hc,le⟩ := q
  have m := tier_margin (t := t) ⟨(begin_bound d).1.trans ht.1,ht.2⟩
  have H : Shares.Valid (curve u p t c) := contour_valid p _ _ _
  obtain ⟨r,hr,b,cost⟩ := of_trial H x y m le
  exact ⟨_,c,r,hr,fixed_interaction d k ht,hc,b,cost⟩

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @trial_price
#check @of_trial
#check @Reduced.point
#print axioms trial_price
#print axioms of_trial
#print axioms Reduced.point
