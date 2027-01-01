module

public import Ruler170.SpillBasis

/-! Masa del filtro inclinado por paridad antes de acotar los dos cuadrados. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Wide

def germ : ℝ → ℝ := (Icc (-0.11:ℝ) 0.11).indicator (fun z ↦ exp (2*z))

theorem germ_good : Good germ := (restricted (by fun_prop :
    Continuous (fun z : ℝ ↦ exp (2*z))) (a := -0.11) (b := 0.11)).good

theorem germ_at {z : ℝ} (h : z ∈ Icc (-0.11:ℝ) 0.11) : germ z = exp (2*z) :=
  indicator_of_mem h _

theorem germ_mass {k : Tilt} (L : Light k) : (∫ z, germ z ∂k.K) ≤ 1.001 := by
  have E := integral_map (μ := k.K) measurable_neg.aemeasurable
    (f := germ) germ_good.meas.aestronglyMeasurable
  rw [k.symm] at E
  have I : Integrable (fun z ↦ germ (-z)) k.K :=
    (germ_good.comp measurable_neg).integrable _
  have N := (square_int k).const_mul 8
  have B : (∫ z, germ z + germ (-z) ∂k.K) ≤ ∫ z, 2+8*z^2 ∂k.K := by
    refine integral_mono_ae ((germ_good.integrable _).add I) ((integrable_const _).add N) ?_
    filter_upwards [k.band] with z hz
    change germ z + germ (-z) ≤ 2+8*z^2
    rw [germ_at hz,germ_at ⟨by linarith only [hz.2],by linarith only [hz.1]⟩]
    have a := (abs_le.mp (abs_exp_sub_one_sub_id_le (x := 2*z)
      (abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩))).2
    have b := (abs_le.mp (abs_exp_sub_one_sub_id_le (x := 2*(-z))
      (abs_le.mpr ⟨by linarith only [hz.2],by linarith only [hz.1]⟩))).2
    linarith only [a,b]
  rw [integral_add (germ_good.integrable _) I,← E,integral_add (integrable_const _) N,
    integral_const,probReal_univ,one_smul,integral_const_mul] at B
  unfold Light at L
  linarith only [B,L]

theorem germ_against {a : ℝ} (cap : a ≤ 0.055) {μ ν : Measure ℝ}
    (u : Shares.confined a μ) (v : Shares.confined a ν) (sym : ν.map Neg.neg = ν) :
    against μ ν germ = against (tuned 2 μ) (tuned 2 ν) (fun _ ↦ 1) := by
  simp only [against,tuned_apply,mul_one,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [u] with x hx
  have E := integral_map (μ := ν) measurable_neg.aemeasurable
    ((germ_good.meas.comp (measurable_const.sub measurable_id) :
      Measurable fun y ↦ germ (x-y)).aestronglyMeasurable)
  rw [sym] at E
  refine E.trans (integral_congr_ae ?_)
  filter_upwards [v] with y hy
  change germ (x- -y) = exp (2*x) * exp (2*y)
  rw [germ_at ⟨by linarith only [cap,hx.1,hy.1],by linarith only [cap,hx.2,hy.2]⟩,
    ← exp_add]
  congr 1
  ring

variable {k : Tilt} (p : Profiles k)

theorem tilted_mass (ev : p.Even) :
    (∫ y, exp (-2*y) ∂k.H) = ∫ y, germ y ∂k.K := by
  have C := p.match_H (fun _ ↦ 1) continuous_const
  simp only [mul_one] at C
  rw [C,p.plain _ germ_good]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have a := p.fits i
  have e := ev i
  rw [Factor.pairing,Factor.pairing,germ_against p.cap a.1 a.1 e.1,
    germ_against p.cap a.1 a.2 e.2,germ_against p.cap a.2 a.1 e.1,germ_against p.cap a.2 a.2 e.2]
  rfl

theorem tilted_cap (ev : p.Even) (L : Light k) : (∫ y, exp (-2*y) ∂k.H) ≤ 1.001 :=
  (tilted_mass p ev).trans_le (germ_mass L)

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.germ_mass
#check @Wide.germ_against
#check @Wide.tilted_mass
#check @Wide.tilted_cap
#print axioms Wide.germ_mass
#print axioms Wide.germ_against
#print axioms Wide.tilted_mass
#print axioms Wide.tilted_cap
