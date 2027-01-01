module

public import Ruler170.NearMix

/-! Aplicación al control de la media de las dos normas de la ventana superior. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace NearPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact

open RawPrice


variable {u : Front} {s : Setup} {t w z : ℝ}

theorem integrable_power (u : Front) (t w z : ℝ) : Integrable (translatedPower u t w z) := by
  have E := trace_ok u t w z
  exact ((E.regular.second.comp_add_right z).add proxy_ok.regular.second).sub
    ((Shares.prod proxy_ok E).const_mul (2:ℝ))

theorem power_eq (u : Front) (t w z : ℝ) :
    (∫ x, translatedPower u t w z x) =
      Spectral.weight (image u.b w (u.third t-trim u t) (u.fourth t) proxy z) := by
  have E := trace_ok u t w z
  have P := proxy_ok.regular.second
  have V := E.regular.second.comp_add_right z
  have C := Shares.prod proxy_ok E
  have A := C.const_mul (2:ℝ)
  unfold translatedPower
  have V₁ : Integrable (fun x ↦ traceAt u t w z (x+z)^2 + proxy x ^ 2) := V.add P
  have V₂ : Integrable (fun x ↦ traceAt u t w z x ^ 2 + proxy x ^ 2) := E.regular.second.add P
  rw [integral_sub V₁ A,integral_add V P,
    integral_add_right_eq_self (fun x ↦ traceAt u t w z x ^ 2) z,← integral_add E.regular.second P,
    ← integral_sub V₂ A]
  unfold Spectral.weight
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change traceAt u t w z x ^ 2 + proxy x ^ 2 - 2*(proxy x * traceAt u t w z x) =
    (traceAt u t w z x - proxy x)^2
  ring

theorem power_zero (b : 0.16019 ≤ u.b) (p : w ≤ 0.055) (q : |z| ≤ 0.055)
    {x : ℝ} (j : x ∉ window) : translatedPower u t w z x = 0 := by
  obtain ⟨L,R⟩ := abs_le.mp q
  have H : x+z ∉ Icc (u.b-w) (1+w) := by
    intro k
    exact j ⟨by linarith only [b,k.1,p,R],by linarith only [k.2,p,L]⟩
  have V : x ∉ Ioo b₀ 1 := fun k ↦ j ⟨le_trans (by norm_num [b₀]) k.1.le,
    le_trans k.2.le (by norm_num)⟩
  rw [translatedPower,trace_off H,proxy_support _ V]
  ring

theorem Data.mean_bound (d : Data u s) (h : t ∈ Icc u.b 0.30) (n : 0 ≤ w) (p : w ≤ 0.055) :
    MeanBound u.b w t (u.third t - trim u t) (u.fourth t) proxy := by
  intro z q
  have U := integrable_power u t w z
  have V := integrable_power u t w (-z)
  have R := (d.mix h q n p).integral (U.add V).integrableOn
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
    rw [power_zero d.levels.start p q hx,power_zero d.levels.start p ((abs_neg _).trans_le q) hx,
      zero_add]),integral_add U V,power_eq,power_eq] at R
  exact R

theorem Data.near (d : Data u s) {k : Tilt} (p : Profiles k) (v : p.Even) (j : LightPair p) :
    Extra.Near u p :=
  estimate p v j d.levels.start d.levels.low proxy_ok proxy_error
    (fun _ m ↦ d.mean_bound ⟨m.1,m.2.le⟩ p.nonneg p.cap)

end NearPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @NearPrice.power_eq
#check @NearPrice.Data.mean_bound
#check @NearPrice.Data.near
#print axioms NearPrice.power_eq
#print axioms NearPrice.Data.mean_bound
#print axioms NearPrice.Data.near
