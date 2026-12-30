module

public import Ruler170.SpillDirect
import all Ruler170.DriftTransport

/-! Aplicación del pago directo al test del frente de una medida marcada. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes

variable {k : Tilt} {s : Setting}

/-- Se paga el precio calculado con la masa real del hueco. -/
def Payment (u : Front) (p : Profiles k) (A : Axes) : Prop :=
  ∀ t ∈ Ioo (0:ℝ) u.b, u.γ*Shares.gap.price A (contours p u.b (u.first t) (u.second t)) ≤
    u.gapValue k t + rebate (fee u.V) t

def Rates (u : Front) (k : Tilt) : Prop :=
  ∀ t ∈ Ioo (0:ℝ) u.b, u.γ * Translation.price t ≤ u.gapValue k t + rebate (fee u.V) t

theorem Rates.of_box {u : Front} (e : u.γ ≤ 0.004416)
    (env : ∀ t ∈ Ioo (0:ℝ) u.b, Translation.Enclosure (fee u.V) t (u.gapValue k t)) :
    Rates u k := fun t h ↦ Translation.pointwise (env t h) e

theorem Rates.pay {u : Front} {p : Profiles k} (a : Rates u k) (b : Low u p)
    (g : 0 ≤ u.γ) : Payment u p chosen :=
  fun t h ↦ (mul_le_mul_of_nonneg_left (b t h) g).trans (a t h)

theorem pay_gap (d : LocalBounds s.a s.b s.μ) (w : Corners s) (h : hill w)
    (p : Profiles k) (A : Axes) (e : Payment (front s w) p A) :
    -5.70*s.fee*s.V ≤ (s.tests_core_five d k w).G + s.γ*Shares.power (s.components p.T) +
      Shares.gap.joint A (s.components p.T) := by
  let u := s.tests_core_five d k w
  let F := s.components p.T
  let ν := (Dual.cross s.μ).restrict (Ioo 0 s.b)
  have m : ν.real univ = s.A*s.γ := by
    rw [Setting.A,Setting.γ,Dual.gap_eq,mul_div_cancel₀ _ s.small.ne',measureReal_restrict_apply_univ]
  have i := (Borel.good u.gapTest).integrable ν
  have sm : ν.real (Ioo 0 0.02) / s.A ≤ 5.70*s.V := by
    have hb := s.sol.1.start.1
    have sub : Ioo (0:ℝ) 0.02 ⊆ Ioo 0 s.b := Ioo_subset_Ioo le_rfl (by linarith)
    rw [measureReal_restrict_apply measurableSet_Ioo,inter_eq_left.mpr sub]
    exact d.small
  have hp : 0 ≤ Shares.gap.joint A F := add_nonneg
    (add_nonneg (mul_nonneg Shares.gap.base.le (power_pos F))
      (mul_nonneg Shares.gap.first (projection_pos _ _)))
    (mul_nonneg Shares.gap.second (projection_pos _ _))
  have g : (∫ t, u.gapTest.val t + Shares.power F ∂ν) =
      s.A*(u.G + s.γ*Shares.power F) := by
    rw [integral_add i (integrable_const _), integral_const,smul_eq_mul,m,
      show (∫ t, u.gapTest.val t ∂ν) = _ from u.gap_integral]
    ring
  apply direct (f := fun t ↦ u.gapTest.val t + Shares.power F) s.small m hp s.fee_nonneg sm (i.add (integrable_const _)) g
  have l := (near_of_arc Enclose.verified_residuals.narrow.toTables.arc s).1
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact direct_point A (s.valid p.T) (p.valid _ _ _) d.gap_lo (e t ht)
    (p.gap_core_five w d t l h ht)

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Rates.of_box
#check @Rates.pay
#check @pay_gap
#print axioms Rates.of_box
#print axioms Rates.pay
#print axioms pay_gap
