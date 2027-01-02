module

public import Ruler170.GapTariffBands

/-! Diferencias con error absoluto. No se piden cotas relativas al paso, que puede ser arbitrariamente pequeño. -/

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

def Bend (f : ℝ → ℝ) (e : ℝ) :=
  ∀ s ∈ Icc (-0.11:ℝ) 0.11, ∀ z ∈ Ioo (-(1/20:ℝ)) (1/20),
    2*f s - e - 10*z^2 - 0.0066*|z| ≤ f (s+z) + f (s-z)

def Descent (f : ℝ → ℝ) (e : ℝ) :=
  ∀ t ∈ Ioc (0:ℝ) 0.05, ∀ s ∈ Icc (-0.11:ℝ) 0.11,
    2*(3.3*t^2-0.0007*t) - e - (25*t+0.07)*s^2 ≤
      f s - f (s+t) + (f (-s) - f (-s+t))

variable {u : Front} {A : Axes} {Z : Test}

theorem law_error (d : Domain (exactSource A Z) u)
    (j : Bend (D u).val 0.000005) (k : Tilt) :
    -(10*u.V) - 0.0033*√(2*u.V) - 0.0000025 ≤ changeLaw u k := by
  have ha := law_int (f := fun z ↦ z^2) d (by fun_prop)
  have hb := law_int (f := fun z ↦ |z|) d (by fun_prop)
  have h : ∀ s ∈ Icc (-0.11:ℝ) 0.11,
      -(10*u.V) - 0.0033*√(2*u.V) - 0.0000025 ≤ (increment u).val s := by
    intro s hs
    have H : Good (fun z ↦ (D u).val (z+s)) :=
      (Borel.good (D u)).comp (measurable_id.add measurable_const)
    have i : Integrable (fun z ↦ 2*(D u).val s - 0.000005 - 10*z^2) u.law :=
      (integrable_const _).sub (ha.const_mul _)
    have E : (∫ z, 2*(D u).val s - 0.000005 - 10*z^2 - 0.0066*|z| ∂u.law) ≤
        2 * ∫ z, (D u).val (z+s) ∂u.law := by
      apply symmetric d.even H (i.sub (hb.const_mul _))
      filter_upwards [d.support] with z hz
      change 2*(D u).val s - 0.000005 - 10*z^2 - 0.0066*|z| ≤ (D u).val (z+s) + (D u).val (-z+s)
      rw [add_comm z s,add_comm (-z) s,← sub_eq_add_neg]
      exact j s hs z hz
    rw [integral_sub i (hb.const_mul _),integral_sub (integrable_const _) (ha.const_mul _),
      integral_const,smul_eq_mul,d.mass,integral_const_mul,integral_const_mul,d.moment] at E
    rw [increment_eq]
    linarith only [E,law_abs d]
  have e := integral_mono_ae (integrable_const _) ((Borel.good (increment u)).integrable k.K)
    (k.band.mono h)
  rw [integral_const,probReal_univ,one_smul] at e
  exact e

theorem step_error (j : Descent (R u).val 0.000005) (k : Tilt)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 0.05) :
    3.3*t^2 - 0.0007*t - 0.0000025 - (25*t+0.07)/2*moment k ≤ changeStep u k t := by
  have g : Good (fun s ↦ (R u).val s - (R u).val (s+t)) :=
    (Borel.good (R u)).sub ((Borel.good (R u)).comp (measurable_id.add measurable_const))
  have b := (square_int k).const_mul (25*t+0.07)
  have h : (∫ s, 2*(3.3*t^2-0.0007*t) - 0.000005 - (25*t+0.07)*s^2 ∂k.K) ≤
      2*changeStep u k t := by
    apply symmetric k.symm g ((integrable_const _).sub b)
    exact k.band.mono (j t ht)
  rw [integral_sub (integrable_const _) b,integral_const,probReal_univ,one_smul,
    integral_const_mul] at h
  unfold moment
  linarith only [h]

theorem short_rates (d : Domain (exactSource A Z) u)
    {k : Tilt} (p : Profiles k) (v : p.Even) (m : Scaled k u.V) (h : u.V ≤ 0.00001622)
    (j : Bend (D u).val 0.000005) (b : Descent (R u).val 0.000005) :
    ShortRates u k := by
  apply short_of_floor d m h
  intro t ht a c q
  have f : t ∈ Icc (0:ℝ) 0.05 := ⟨ht.1.le,ht.2⟩
  have x : tailPay u k t ≤ 0.029*t := terminal d p v m.light f
  rw [formula_small d k f,floor]
  linarith only [law_error d j k,step_error b k ht,x,cross_cost d k f q]

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.law_error
#check @Gap.step_error
#check @Gap.short_rates
#print axioms Gap.law_error
#print axioms Gap.step_error
#print axioms Gap.short_rates
