module

public import Ruler170.JointRanges
public import Ruler170.GramBandMoment

/-! Aproximación cúbica uniforme del peso hiperbólico en todos los taps. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

def weight (x : ℝ) := x + (2/3:ℝ)*x^3

theorem hyper_error {t : ℝ} (p : 0 ≤ t) (q : t ≤ dx) :
    |hyper t - weight t| ≤ dx^5 := by
  have E : |2*t| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; linarith only [q,Band.mesh_upper]
  have F := abs_le.mp (Real.exp_bound E (n := 5) (by decide))
  have G := abs_le.mp (Real.exp_bound (x := -(2*t)) (by rwa [abs_neg]) (n := 5) (by decide))
  rw [hyper,Real.sinh_eq,weight,abs_le]
  norm_num [Finset.sum_range_succ,Nat.factorial,abs_of_nonneg p] at F G
  constructor <;> linarith only [F.1,F.2,G.1,G.2,pow_le_pow_left₀ p q 5,pow_nonneg p 5]

theorem cont : Continuous weight := by unfold weight; fun_prop

theorem on_zone {f g : ℝ → ℝ} (p : Borel.Good f) (c : Continuous g) (z : ℝ) :
    IntegrableOn (fun s ↦ f s * g (portion z s)) (zone z) := by
  obtain ⟨C,h⟩ := p.bdd
  have E : Continuous (fun t ↦ g (portion z t)) := c.comp (by unfold portion; fun_prop)
  exact (E.integrableOn_Icc.mono_set Ioo_subset_Icc_self).bdd_mul (c := C)
    p.meas.aestronglyMeasurable (ae_of_all _ fun t ↦ (Real.norm_eq_abs _).trans_le (h t))

theorem tap_error {f : ℝ → ℝ} (p : Borel.Good f) (a : ∀ s, |f s| ≤ 16) (z : ℝ) :
    |tap hyper f z - tap weight f z| ≤ 32*dx^5 := by
  have H (s : ℝ) (u : s ∈ zone z) :
      ‖f s * hyper (portion z s) - f s * weight (portion z s)‖ ≤ 16*dx^5 := by
    rw [Real.norm_eq_abs,← mul_sub,abs_mul]
    exact mul_le_mul (a s) (hyper_error (Trace.width u).le (sub_le_self _ (abs_nonneg _)))
      (abs_nonneg _) (by norm_num)
  have D := dx_pos
  have L := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := zone z) measure_Ioo_lt_top H
  rw [tap,tap,← sub_div,abs_div,abs_of_pos D,div_le_iff₀ D,
    ← integral_sub (tap_int p z) (on_zone p cont z),← Real.norm_eq_abs]
  apply L.trans
  rw [zone,Real.volume_real_Ioo_of_le (by linarith only [D])]
  exact le_of_eq (by ring)

theorem scaled_error {f : ℝ → ℝ} (p : Borel.Good f) (a : ∀ s, |f s| ≤ 16) (z : ℝ)
    {v : ℝ} (h : |v| ≤ 2^40) :
    |v * tap hyper f z - v * tap weight f z| ≤ 0.005 := by
  rw [← mul_sub,abs_mul]
  have E := (tap_error p a z).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ dx_pos.le Band.mesh_upper 5) (by norm_num))
  exact (mul_le_mul h E (abs_nonneg _) (by norm_num)).trans (by norm_num)

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.hyper_error
#check @Cubic.tap_error
#check @Cubic.scaled_error
#print axioms Cubic.hyper_error
#print axioms Cubic.tap_error
#print axioms Cubic.scaled_error
