module

public import Ruler170.RigidPayment
public import Ruler170.RigidSpill
import all Ruler170.DriftTransport

/-! Comparación cuantitativa bajo las cinco cotas, también en varianza nula. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine.Spill.Reserve
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace
open Ruler170.Localization.Drift IntegerAxes Smooth

open Ruler170.Reduction Extra

theorem margin_bound (s : Setting) (w : Corners s) (A : Axes) (g : Capped s.μ)
    (d : LocalBounds s.a s.b s.μ) (h : Shares.hill w) (r : ResidualTests s.b s.h s.p)
    (cmp : Energy.Uniform (Forms.recipe s w A)) {k : Tilt} {p : Profiles k} {price : ℝ}
    (even : p.Even) (c : LossCap p s.V price)
    (pay : Payment (front s w) p A)
    (high : ∀ t ∈ Icc s.b 1, Admissible (front s w) p A t)
    (b : PaidStrong (front s w) p (price + 0.000001*(s.V+s.β^2))) :
    0.000001*(s.V+s.β^2) + 0.0000002*s.energy k + s.z^2/(2*s.m) ≤
      s.J + s.J^2/(2*s.m) := by
  let u := s.tests_core_five d k w
  let x := p.horizontal A s
  let y := p.vertical A s
  have gap' := pay_gap d w h p A pay
  have ex := enough_plain g d w p even A high
  unfold Share.joint at gap' ex
  rw [s.power_eq_core_five d w p.match_H] at gap' ex
  have quad := Energy.quadratic_five s w A d even c r cmp
  have main := covers_strong d b
  apply le_trans _ (u.upper g.feasible)
  rw [u.cluster_sum]
  change -5.70*s.fee*s.V ≤ u.G + s.γ*s.energy k +
    (0.010*s.energy k + 0.5*x + 0.20*y) at gap'
  change 0 ≤ u.E + (0.012*s.energy k + 0.5*x + 0.05*y) at ex
  change 0.041018*s.energy k + x + 0.25*y - price ≤ u.quadratic at quad
  have γ : s.γ ≤ 0.004416 := d.gap_hi
  linarith only [main,quad,gap',ex,mul_le_mul_of_nonneg_right γ (s.norm_nonneg k)]

theorem local_margin (s : Setting) (g : Capped s.μ) (d : LocalBounds s.a s.b s.μ) :
    ∃ k : Tilt, (s.V = 0 → k.H = Measure.dirac 0) ∧
      0.000001*(s.V+s.β^2) + 0.0000002*s.energy k + s.z^2/(2*s.m) ≤
        s.J + s.J^2/(2*s.m) := by
  have M := chosen_model chosen s.a s.b s.h s.w s.p s.sol s.slope
  let w := M.corners s
  have D : Domain (exactSource chosen exactPair.2) (front s w) :=
    domain_of_corners_core_five s w rfl rfl d
  have hv : 0 ≤ s.V := Gap.law_pos D
  obtain ⟨k,p,b,even,hc,lw,sm,j,pt⟩ := closed_filters s.V ⟨hv,d.var_le⟩
  have K := b.scaled hv d.var_le
  have B := tariff_proved D d.var_le b
  have E := Law.laws D p even K.light d.var_le lw
  have fp := Smooth.fixed p even sm RawPrice.prices
    ⟨NearPrice.data_low.near p even j,NearPrice.data_high.near p even j⟩
  obtain ⟨low,close⟩ := fixed_prices D fp E
  have R := Gap.rates D p even K d.var_le
  have n := (near_of_arc Enclose.verified_residuals.narrow.toTables.arc s).2
  refine ⟨k,pt,?_⟩
  apply margin_bound s w chosen g d M.order M.residual _ even hc
    (R.pay low D.gap.1) (all_prices D even K.light close)
    (receipt_strong D ⟨hv,d.var_le⟩ even K.light B)
  exact fun _ a o r hr ↦ Joint.signal_bound (Forms.regular s w chosen) n M.fit hr
    (IntegerAxes.signs r hr) (Panels.chosen_bounds r hr) a o

#check @local_margin
#print axioms margin_bound
#print axioms local_margin
end Ruler170.Affine.Spill.Reserve
