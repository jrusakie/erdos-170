module

public import Ruler170.PriceBox

/-! Integral ponderada de la variación, incluida la discontinuidad en uno. -/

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

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem slope_flat : Boxed u.pT 0.85 1 2.6 := by
  intro x hx
  obtain ⟨w,S⟩ := d.stationary
  have G : x ∈ Icc u.b 1 := ⟨by linarith only [hx.1,(begin_bound d).2],hx.2⟩
  have j : 1-u.b < x := by linarith only [hx.1,(begin_bound d).1]
  have a : u.a * u.h x + Stationary.corr u.h u.h x = 1 := S.1.eqn _ G
  have b := d.variation.eqn _ G
  rw [Gap.far_zero u.primal u.primal j,add_zero] at a
  rw [Stationary.linear,Gap.far_zero u.primal u.slope j,Gap.far_zero u.slope u.primal j,
    add_zero,add_zero] at b
  have M : u.a^2*u.p x = -1 := by
    rw [sq,mul_assoc,b,mul_neg,a]
  have n : 0.626 ≤ u.a := le_trans (by norm_num) (atom_band d).1
  have e := pow_le_pow_left₀ (by norm_num) n 2
  change |u.p x| ≤ 2.6
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le (by norm_num) e)
  rw [← abs_of_nonneg (sq_nonneg u.a),← abs_mul,M,abs_of_nonneg (sq_nonneg u.a)]
  norm_num
  linarith only [e]

theorem slope_inner : Boxed u.pT 0.35 0.85 4 := by
  intro x hx
  obtain ⟨w,S⟩ := d.stationary
  have G : x ∈ Icc u.b 1 :=
    ⟨by linarith only [hx.1,(begin_bound d).2],hx.2.trans (by norm_num)⟩
  have L := (S.freeze_info G).1
  have J : max b₀ x ∈ Icc (edge (35*10^43)) (edge (85*10^43)) := by
    rw [show edge (35*10^43) = 0.35 by norm_num [edge,B],
      show edge (85*10^43) = 0.85 by norm_num [edge,B]]
    exact ⟨hx.1.trans (le_max_right _ _),max_le (by norm_num [b₀]) hx.2⟩
  have C := from_box (Data.cert slope_ok slope_middle _ L J)
  norm_num at C
  change |u.p x| ≤ 4
  rw [abs_le]
  constructor <;> linarith only [C.1,C.2,abs_le.mp (S.p_close d.variation x G)]

theorem slope_price : 4 * flux u.pT 4 1.16 ≤ 680 := by
  obtain ⟨w,S⟩ := d.stationary
  have a : Boxed u.pT 0 0.16 0 := by
    intro x hx
    change |u.p x| ≤ 0
    rw [u.slope.off x (fun H ↦ (by linarith only [hx.2,(begin_bound d).1,H.1] : False)),abs_zero]
  have b : Boxed u.pT 0.16 0.35 5.284 := fun x _ ↦ S.p_top d.variation x
  rw [stopped u.pT 4 (show (1:ℝ) ≤ 1.16 by norm_num) (fun x hx ↦
    u.slope.off x (fun H ↦ hx.1.not_ge H.2))]
  linarith only [flux_zero u.pT 4,growth br0 br1600 (by norm_num) a,
    growth br1600 br3500 (by norm_num) b,growth br3500 br8500 (by norm_num) (slope_inner d),
    growth br8500 br10000 (by norm_num) (slope_flat d)]

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.slope_price
#print axioms Wide.slope_price
