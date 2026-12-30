module

public import Ruler170.ReserveCenterShift

/-! Del error de las tablas de D al de las funciones centradas. -/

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

theorem row_minus {β t : ℝ} (hb : |β| ≤ 0.01) (h : t ∈ Icc (0:ℝ) 0.16) :
    |(fixedD β (-t)-fixedD β 0) - (negativeRow β t-negativeRow β 0)| ≤ 1e-9 := by
  have E := negative_table hb (t := 0) ⟨le_rfl,by norm_num⟩
  rw [neg_zero] at E
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp (negative_table hb h),abs_le.mp E])

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem close_G {t : ℝ} (h : t ∈ Icc (0:ℝ) 0.16) :
    |changeD u t - (centeredS t - centeredS 0 - (negativeRow 0 t - negativeRow 0 0))| ≤ 6.27e-8 := by
  obtain ⟨_,Q⟩ := d.stationary
  have E := mul_le_mul Q.atom_close (tangent_change d h) (abs_nonneg _) (by norm_num)
  rw [← abs_mul,tangent_scale d,tangent_scale d] at E
  rw [changeD,tangent_scale d,tangent_scale d,centeredS,centeredS,abs_le]
  unfold a₀ at E ⊢
  have P := row_minus (β := 0.01) (by norm_num) h
  have N := row_minus (β := -0.01) (by norm_num) h
  constructor <;> linarith only [abs_le.mp E,abs_le.mp P,abs_le.mp N]

theorem center_error {t : ℝ} (h : t ∈ Icc (0:ℝ) 0.16) :
    |(solo u).val t + (solo u).val (-t) - (centeredS t - centeredS 0)| ≤ 6.38e-8 ∧
    |(together u).val t + (together u).val (-t) + (centeredT t - centeredT 0)| ≤ 6.48e-8 := by
  have Z0 : fixedD 0 0 = 1 := by rw [D0 d,slice_base,normalized d]
  obtain ⟨s,j⟩ := separate_at d h
  have G := abs_le.mp (close_G d h)
  have N := abs_le.mp (row_minus (β := 0) (by norm_num) h)
  have H := abs_le.mp (forward_table (β := 0) (by norm_num)
    (t := t) ⟨h.1,by linarith only [h.2]⟩)
  have C := abs_le.mp (forward_table (β := 0) (by norm_num) (t := 0) ⟨le_rfl,by norm_num⟩)
  rw [s,j,dropD,dropD,centeredT,centeredT,abs_le,abs_le]
  constructor <;> constructor <;> linarith only [Z0,G,N,H,C]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.close_G
#check @Reserve.center_error
#print axioms Reserve.close_G
#print axioms Reserve.center_error
