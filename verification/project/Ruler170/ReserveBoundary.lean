module

public import Ruler170.ReserveAnchorRows

/-! El borde no cuesta nada. El soporte efectivo de la onda queda dentro del tramo positivo de la variación. -/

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



theorem left_box :
    Enclose.slope.check knot (3202*10^41) ⟨100000,6000000⟩ 4 = true := by
  decide +kernel

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem left_pos {x : ℝ} (h : x ∈ Icc u.b 0.3202) : 0 ≤ u.p x := by
  obtain ⟨w,S⟩ := d.stationary
  have g : x ∈ Icc u.b 1 := ⟨h.1,h.2.trans (by norm_num)⟩
  have m : max b₀ x ∈ Icc (edge knot) (edge (3202*10^41)) := by
    rw [knot_eq,show edge (3202*10^41) = 0.3202 by norm_num [edge,B]]
    exact ⟨le_max_left _ _,max_le (by norm_num [b₀]) h.2⟩
  have C := from_box (Data.cert slope_ok left_box _ (S.freeze_info g).1 m)
  norm_num at C
  linarith only [C.1,abs_le.mp (S.p_close d.variation x g)]

theorem boundary_nonpos (k : Tilt) : boundary u k ≤ 0 := by
  rw [boundary,upper_eq u d.even,cost_density k u.b (up_int u),
    supported_read (f := u.pT) u.slope,signed_read]
  apply integral_nonpos_of_ae
  filter_upwards with x
  change u.p x * (mask u.b x * (mean (reflectH k) (upWave u)).val x) ≤ 0
  by_cases a : x ∈ Icc u.b 1
  · rw [mask,indicator_of_mem a]
    obtain ⟨_,l,r⟩ := tilt_band d k a
    rcases le_total x 0.3202 with b|b
    · exact mul_nonpos_of_nonneg_of_nonpos (left_pos d ⟨a.1,b⟩)
        (mul_nonpos_of_nonneg_of_nonpos (by unfold Borel.weight; positivity) r)
    have h : (mean k.K (prob u)).val x = 0 := by
      rw [mean_apply]
      apply integral_eq_zero_of_ae
      filter_upwards [k.band] with z hz using prob_off d
        (by linarith only [b,hz.2,(begin_bound d).2])
    rw [h,mul_zero] at l
    rw [le_antisymm r l,mul_zero,mul_zero]
  rw [u.slope.off _ a,zero_mul]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.left_box
#check @Reserve.left_pos
#check @Reserve.boundary_nonpos
#print axioms Reserve.left_box
#print axioms Reserve.left_pos
#print axioms Reserve.boundary_nonpos
