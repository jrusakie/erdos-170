module

public import Ruler170.GapSymmetric

/-! Reducción del promedio doble a dos diferencias simétricas de funciones de una variable. -/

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

/-- Las tres pruebas de funciones ya no contienen leyes auxiliares. -/
def Curvature (u : Front) (a c : ℝ) :=
  ∀ s ∈ Icc (-0.11:ℝ) 0.11, ∀ z ∈ Ioo (-(1/20:ℝ)) (1/20),
    2*(D u).val s - a*z^2 - c*|z| ≤ (D u).val (s+z) + (D u).val (s-z)

def Smooth (u : Front) (t L : ℝ) :=
  ∀ s ∈ Icc (-0.11:ℝ) 0.11,
    (R u).val (s+t) - (R u).val s + ((R u).val (-s+t) - (R u).val (-s)) -
      2*((R u).val t - (R u).val 0) ≤ L*s^2

def Drop (u : Front) (t q : ℝ) := q ≤ (R u).val 0 - (R u).val t

variable {u : Front} {A : Axes} {Z : Test}

theorem law_lower (d : Domain (exactSource A Z) u) {a c : ℝ}
    (j : Curvature u a c) (hc : 0 ≤ c) (k : Tilt) :
    -(a*u.V) - c/2*√(2*u.V) ≤ changeLaw u k := by
  have ha := law_int (f := fun z ↦ z^2) d (by fun_prop)
  have hb := law_int (f := fun z ↦ |z|) d (by fun_prop)
  have h : ∀ s ∈ Icc (-0.11:ℝ) 0.11,
      -(a*u.V) - c/2*√(2*u.V) ≤ (increment u).val s := by
    intro s hs
    have H : Good (fun z ↦ (D u).val (z+s)) :=
      (Borel.good (D u)).comp (measurable_id.add measurable_const)
    have i : Integrable (fun z ↦ 2*(D u).val s - a*z^2) u.law :=
      (integrable_const _).sub (ha.const_mul _)
    have E : (∫ z, 2*(D u).val s - a*z^2 - c*|z| ∂u.law) ≤
        2 * ∫ z, (D u).val (z+s) ∂u.law := by
      apply symmetric d.even H (i.sub (hb.const_mul _))
      filter_upwards [d.support] with z hz
      change 2*(D u).val s - a*z^2 - c*|z| ≤ (D u).val (z+s) + (D u).val (-z+s)
      rw [add_comm z s,add_comm (-z) s,← sub_eq_add_neg]
      exact j s hs z hz
    rw [integral_sub i (hb.const_mul _),integral_sub (integrable_const _) (ha.const_mul _),
      integral_const,smul_eq_mul,d.mass,integral_const_mul,integral_const_mul,d.moment] at E
    rw [increment_eq]
    linarith only [E,mul_le_mul_of_nonneg_left (law_abs d) hc]
  have e := integral_mono_ae (integrable_const _) ((Borel.good (increment u)).integrable k.K)
    (k.band.mono h)
  rw [integral_const,probReal_univ,one_smul] at e
  exact e

theorem step_lower {t q L : ℝ} (m : Smooth u t L) (n : Drop u t q) (k : Tilt) :
    q - L/2*(∫ s, s^2 ∂k.K) ≤ changeStep u k t := by
  have g : Good (fun s ↦ (R u).val s - (R u).val (s+t)) :=
    (Borel.good (R u)).sub ((Borel.good (R u)).comp (measurable_id.add measurable_const))
  have b := (square_int k).const_mul L
  have h : (∫ s, 2*q - L*s^2 ∂k.K) ≤ 2*changeStep u k t := by
    apply symmetric k.symm g ((integrable_const _).sub b)
    filter_upwards [k.band] with s hs
    change 2*q - L*s^2 ≤ (R u).val s - (R u).val (s+t) +
      ((R u).val (-s) - (R u).val (-s+t))
    unfold Drop at n
    linarith only [m s hs,n]
  rw [integral_sub (integrable_const _) b,integral_const,probReal_univ,one_smul,
    integral_const_mul] at h
  linarith only [h]

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.law_lower
#check @Gap.step_lower
#print axioms Gap.law_lower
#print axioms Gap.step_lower
