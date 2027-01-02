module

public import Ruler170.GapEndIntegral

/-! El segundo momento paga los cruces de la meseta terminal. -/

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

theorem tilt_wedge (k : Tilt) :
    (∫ z, negSquare (-z) ∂k.H) ≤ 1.3*(moment k/2) := by
  have i : Integrable (fun z ↦ negSquare (-z)) k.K := by
    refine (square_int k).mono' (by unfold negSquare; fun_prop) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (negSquare_nonneg _)]
    exact (le_add_of_nonneg_left (negSquare_nonneg z)).trans_eq (negSquare_add z)
  have e := integral_map (μ := k.K) measurable_neg.aemeasurable
    (f := negSquare) (by unfold negSquare; fun_prop)
  rw [k.symm,half k.symm (square_int k)] at e
  have h := integral_mono_measure k.dom
    (ae_of_all _ (fun z ↦ negSquare_nonneg (-z))) i.smul_measure_nnreal
  rw [integral_smul_nnreal_measure, NNReal.smul_def,smul_eq_mul,← e] at h
  exact h

theorem terminal_long {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)
    {k : Tilt} (p : Profiles k) (v : p.Even) (L : Light k)
    {t : ℝ} (ht : t ∈ Icc 0 u.b) :
    tailPay u k t ≤ 0.029*(t-1.47*t^2) + 0.612 * moment k := by
  let f := (1/u.A) • u.panel - acting u.b u.shape
  have h : 0 ≤ t-1.47*t^2 := by
    linarith only [mul_le_mul_of_nonneg_left (ht.2.trans (begin_bound d).2) ht.1,ht.1]
  have i := h_integrable (g := fun z ↦ exp (-4*z)) k (by fun_prop)
  have j := h_integrable (g := fun z ↦ negSquare (-z)) k (by unfold negSquare; fun_prop)
  have a : read (u.upper k) (endFace t) ≤
      ∫ z, 0.017952 * (t-1.47*t^2) * exp (-4*z) + 0.585 * negSquare (-z) ∂k.H := by
    rw [Front.upper,read_mean]
    exact integral_mono_ae ((Borel.good (Borel.slice (endFace t) f)).integrable k.H)
      ((i.const_mul _).add (j.const_mul _)) (k.support.mono fun _ hz ↦ end_slice d ht hz.2)
  rw [integral_add (i.const_mul _) (j.const_mul _),integral_const_mul,
    integral_const_mul,mass_reverse p] at a
  have q : read (u.upper k) (endFace t) ≤
      0.017952 * (t-1.47*t^2) * 1.002 + 0.585 * (1.3*(moment k/2)) :=
    a.trans (add_le_add (mul_le_mul_of_nonneg_left (mass_bound p v L)
      (mul_nonneg (by norm_num) h)) (mul_le_mul_of_nonneg_left (tilt_wedge k) (by norm_num)))
  rw [tailPay,right_integral]
  have b := one_shape d
  have m := moment_nonneg k
  exact (mul_le_mul_of_nonneg_left q b.1).trans
    ((mul_le_mul_of_nonneg_right b.2 (by positivity)).trans (by linarith only [h,m]))

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.tilt_wedge
#check @Gap.terminal_long
#print axioms Gap.tilt_wedge
#print axioms Gap.terminal_long
