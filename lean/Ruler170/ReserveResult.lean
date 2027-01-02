module

public import Ruler170.ReserveBill
import all Ruler170.DriftTransport

/-! Aplicación a toda medida finita factible de la tarifa diferenciada por la varianza. -/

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
open Reduction Smooth Extra

def Program : Prop :=
  ∀ v ∈ Ioc (0:ℝ) 0.00001622, ∃ (k : Tilt) (p : Profiles k),
    p.Even ∧ Gap.Scaled k v ∧ LossCap p v (0.1*v) ∧ Law.Ready k v ∧
    LightProfile p ∧ NearPrice.LightPair p ∧
    ∀ u, Domain (exactSource chosen exactPair.2) u → Extended u → u.V = v →
      tariff v u.β ≤ u.available k

theorem exclusion (f : Program) : Exclusion := by
  intro s g d hv
  obtain ⟨k,p,even,K,hc,lw,sm,j,h⟩ := f s.V ⟨hv,d.var_le⟩
  have M := chosen_model chosen s.a s.b s.h s.w s.p s.sol s.slope
  let w := M.corners s
  have D : Domain (exactSource chosen exactPair.2) (front s w) :=
    domain_of_corners_core_five s w rfl rfl d
  have B := h _ D (extended D) rfl
  have E := Law.laws D p even K.light d.var_le lw
  have fp := Smooth.fixed p even sm RawPrice.prices
    ⟨NearPrice.data_low.near p even j,NearPrice.data_high.near p even j⟩
  obtain ⟨low,close⟩ := fixed_prices D fp E
  have R := Gap.rates D p even K d.var_le
  have n := (near_of_arc Enclose.verified_residuals.narrow.toTables.arc s).2
  apply Extra.exclude s w chosen g d M.order M.residual _ even hc
    (R.pay low D.gap.1) (all_prices D even K.light close)
    (Reserve.receipt D ⟨hv,d.var_le⟩ even K.light B)
  exact fun _ a o r hr ↦ Joint.signal_bound (Forms.regular s w chosen) n M.fit hr
    (IntegerAxes.signs r hr) (Panels.chosen_bounds r hr) a o

end Reserve

end Spill
end Ruler170.Affine

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.Wirtinger.Trace.IntegerAxes
open Ruler170.Localization.Drift Ruler170.Affine.Spill

theorem erdos170.reserve_lower (l : AtFive Short.answer) (f : Reserve.Program) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) :=
  erdos170.five_lower l (Reserve.exclusion f)

theorem erdos170.reserve_value (l : AtFive Short.answer) (f : Reserve.Program) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.five_value l (Reserve.exclusion f)

end Erdos170
open Erdos170 Ruler170.Affine.Spill
#print Reserve.Program
#check @Reserve.exclusion
#check @erdos170.reserve_lower
#check @erdos170.reserve_value
#print axioms Reserve.exclusion
#print axioms erdos170.reserve_lower
#print axioms erdos170.reserve_value
