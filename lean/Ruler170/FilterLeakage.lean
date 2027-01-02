module

public import Ruler170.FilterLaw

/-! Pérdida espectral en unidades del perfil y sólo a frecuencias positivas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Filtration
open Wide.Kink




open scoped ComplexConjugate

theorem wave_neg (f : ℝ → ℝ) (t : ℝ) : wave f (-t) = conj (wave f t) := by
  rw [wave,wave,← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_mul,Complex.conj_ofReal,Spectral.phase,Spectral.phase,← Complex.exp_conj]
  simp

theorem wave_abs (f : ℝ → ℝ) (t : ℝ) : ‖wave f |t|‖ = ‖wave f t‖ := by
  rcases le_total 0 t with l|l
  · rw [abs_of_nonneg l]
  rw [abs_of_nonpos l,wave_neg,Complex.norm_conj]

def gate (D x : ℝ) := cos (√0.95)^2 - cos (min (√0.95*x/D) (π/2))^2

def Tail (p : Pair) (r D v : ℝ) :=
  ∀ x, D < x → 0.556406*((∑ i, ‖wave (tilted (2*r) (p i)) x‖^2)*gate D x) ≤ 0.1*v

theorem zoom_leakage {p : Pair} {r D v : ℝ} (h : 0 < r) (d : 0 < D)
    (e : v = 0.95*(r/D)^2) (l : Tail p r D v) : Leakage (zoom r p) v := by
  intro t ht
  have E : Spectral.span v t = √0.95*|r*t|/D := by
    rw [Spectral.span,e,sqrt_mul (by norm_num),sqrt_sq (by positivity),abs_mul,abs_of_pos h]
    ring
  have j : D < |r*t| := by
    rw [E,lt_div_iff₀ d] at ht
    exact lt_of_mul_lt_mul_left ht (by positivity)
  have A : deficit v t = gate D |r*t| := by
    rw [deficit,flat,min_eq_right ht.le,Spectral.base,E,gate]
  rw [A,intensity]
  simpa only [zoom,stretch_wave h,wave_abs] using l _ j

end Filtration

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Filtration.wave_neg
#check @Filtration.wave_abs
#check @Filtration.zoom_leakage
#print axioms Filtration.wave_neg
#print axioms Filtration.wave_abs
#print axioms Filtration.zoom_leakage
