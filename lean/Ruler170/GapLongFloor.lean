module

public import Ruler170.GapEndPayment

/-! Margen restante para los dos cruces en la parte larga del hueco. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

open Stationary Stationary.Solution Enclose

/-- Se usa la distancia al nudo móvil, no la distancia al primer nudo de la tabla. -/
def room (ρ : ℝ) : ℝ :=
  3.4626*(0.16019-ρ)^2 - 0.03302*(0.16019-ρ) - 0.003842

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem long_floor {k : Tilt} (p : Profiles k) (v : p.Even) (m : Scaled k u.V)
    (h : u.V ≤ 0.00001622) {t : ℝ} (ht : t ∈ Ioo (0.05:ℝ) u.b) :
    3.4626*t^2 - 0.03302*t - 0.000402 ≤
      changeLaw u k + changeStep u k t - tailPay u k t := by
  obtain ⟨w,S⟩ := d.stationary
  have b : u.b < b₀ := sub_pos.mp (verified_residuals.narrow.toTables.arc.locate S).2.2.1
  have e : √(2*u.V) ≤ 0.0057 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith only [h]⟩
  have a : 0 < t := lt_trans (by norm_num) ht.1
  have j := law_error d (three.all d).1 k
  have r := long_step (long d) k ⟨a,(ht.2.trans b).le⟩
  have c := terminal_long d p v m.light ⟨a.le,ht.2.le⟩
  linarith only [e,h,j,r,c,m.1,mul_le_mul_of_nonneg_left m.1 a.le,a,sq_nonneg t]

theorem long_pay {k : Tilt} (p : Profiles k) (v : p.Even) (m : Scaled k u.V)
    (h : u.V ≤ 0.00001622) {t : ℝ} (ht : t ∈ Ioo (0.05:ℝ) u.b)
    (j : crossing u k t + supPay u k t ≤ room (u.b-t)) :
    u.γ*Translation.price t ≤ u.gapValue k t := by
  have E : u.γ*Translation.price t ≤ 0.00344 :=
    ((mul_le_mul_of_nonneg_left (min_le_right _ _) d.gap.1).trans
      (mul_le_mul_of_nonneg_right d.gap.2 (sq_nonneg _))).trans (by norm_num)
  have a := sub_nonneg.mpr (begin_bound d).1
  have i : 0 ≤ 3.4626*(t + (0.16019-(u.b-t))) - 0.03302 := by
    linarith only [ht.1,(begin_bound d).2]
  rw [formula d k (by linarith only [ht.1])]
  unfold room at j
  linarith only [long_floor d p v m h ht,j,E,mul_nonneg a i]

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.long_floor
#check @Gap.long_pay
#print axioms Gap.long_floor
#print axioms Gap.long_pay
