module

public import Ruler170.ReserveTails

/-! Efecto del átomo móvil sobre la correlación y la primitiva izquierda. -/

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


open Stationary.Solution Gap
variable {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w)

include S

theorem atom_step : |a^2-a₀^2| ≤ 2e-39 := by
  have E := S.atom_close
  have B : |a+a₀| ≤ 2 := by
    unfold a₀ at *
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp E]
  rw [sq_sub_sq,abs_mul]
  exact (mul_le_mul B E (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem corr_factor {t : ℝ} (ht : t ≤ 1) :
    |a^2 * Stationary.corr h w t - a₀^2 * topCorr t| ≤ 1e-28 := by
  have C := dual_entry S
  have D := primal_entry S
  have H := D.actual.size_le S.1.start (by norm_num) D.top
  have G := C.actual.corr_size C.top D.actual.integrable t
  have g : |Stationary.corr h w t| ≤ 49 := by linarith only [H,G]
  have E := mul_le_mul (atom_step S) g (abs_nonneg _) (by norm_num)
  have L := mul_le_mul (show |a₀^2| ≤ 1 by norm_num [a₀]) (corr_precise S ht)
    (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at E L
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp E,abs_le.mp L]

theorem left_factor {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.16) :
    |a*(∫ x in (1-t)..1, S.extension.val x) - a₀*(topLeft t - topLeft 0)| ≤ 1e-28 := by
  have g : |∫ x in (1-t)..1, S.extension.val x| ≤ 7 := by
    have r : 1-t ≤ 1 := by linarith only [ht.1]
    rw [intervalIntegral.integral_of_le r,← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top (C := 7) ?_).trans ?_
    · intro x hx
      rw [Real.norm_eq_abs,S.extension_on (by linarith only [ht.2,hx.1]) hx.2]
      exact (dual_entry S).top x
    rw [Real.volume_real_Ioc_of_le r]
    linarith only [ht.2]
  have E := mul_le_mul S.atom_close g (abs_nonneg _) (by norm_num)
  have L := mul_le_mul (show |a₀| ≤ 1 by norm_num [a₀]) (left_primitive S ht)
    (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at E L
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp E,abs_le.mp L]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.atom_step
#check @Reserve.corr_factor
#check @Reserve.left_factor
#print axioms Reserve.atom_step
#print axioms Reserve.corr_factor
#print axioms Reserve.left_factor
