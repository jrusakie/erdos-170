module

public import Ruler170.ReserveProbe

/-! El contacto de las dos copias de la ley con el borde se paga con un producto de cuartas potencias. -/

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

theorem good_mod {f : ℝ → ℝ} (h : Good f) : Good fun x ↦ |f x| := by
  obtain ⟨c,q⟩ := h.bdd
  exact ⟨h.meas.abs,c,fun x ↦ by rw [abs_abs]; exact q x⟩

def toll (u : Front) (t s : ℝ) :=
  |u.Y.val (t-s)| + 1.3 * |(acting u.b u.pT).val (t-s)|

theorem toll_good (u : Front) (t : ℝ) : Good (toll u t) :=
  (good_mod ((Borel.good u.Y).comp (measurable_const.sub measurable_id))).add
    ((good_mod ((Borel.good (acting u.b u.pT)).comp (measurable_const.sub measurable_id))).smul 1.3)

theorem double_toll (u : Front) (k : Tilt) (t : ℝ) :
    |(u.Z k - mean k.H (acting u.b u.pT)).val t| ≤ ∫ s, toll u t s ∂k.K := by
  let f := acting u.b u.pT
  have E := integral_mono_measure k.dom (ae_of_all _ (fun s ↦ abs_nonneg (f.val (t-s))))
    (mean_int k.K f t).abs.smul_measure_nnreal
  rw [integral_smul_nnreal_measure, NNReal.smul_def,smul_eq_mul] at E
  have H (μ : Measure ℝ) [IsFiniteMeasure μ] (q : Test) :
      |(mean μ q).val t| ≤ ∫ s, |q.val (t-s)| ∂μ := by
    rw [mean_apply,← norm_eq_abs]
    exact norm_integral_le_of_norm_le (mean_int μ q t).abs (ae_of_all _ (fun _ ↦ le_of_eq (norm_eq_abs _)))
  rw [sub_val,Front.Z,show toll u t = fun s ↦ |u.Y.val (t-s)| + 1.3 * |f.val (t-s)| from rfl,integral_add (mean_int k.K _ t).abs
    ((mean_int k.K f t).abs.const_mul _),integral_const_mul]
  exact (abs_sub ..).trans (add_le_add (H _ _) ((H k.H f).trans E))

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem toll_zero {t s : ℝ} (h : t-s < u.b) : toll u t s = 0 := by
  change |u.Y.val (t-s)| + 1.3 * |mask u.b (t-s)*u.p (t-s)| = 0
  rw [(y_bounds d).left _ h,u.slope.off _ (fun a ↦ h.not_ge a.1)]
  norm_num

theorem toll_cap {s t : ℝ} (hs : |s| ≤ 0.11) (ht : |t| ≤ 0.1) :
    toll u t s ≤ 8.4e9*s^4*t^4 := by
  rcases lt_or_ge (t-s) u.b with l|l
  · rw [toll_zero d l]
    positivity
  have B := (begin_bound d).1
  have G : 0.11*0.05019 ≤ |s*t| := by
    rw [abs_mul]
    linarith only [B,l,le_abs_self (t-s),abs_sub t s,mul_nonneg (sub_nonneg.mpr hs)
      (show 0 ≤ 0.11-|t| by linarith only [ht])]
  have F := pow_le_pow_left₀ (by norm_num) G 4
  rw [← abs_pow,abs_of_nonneg (by positivity),mul_pow s] at F
  have m : t-s ≤ 0.21 := by linarith only [(abs_le.mp ht).2,(abs_le.mp hs).1]
  have e : t-s ∈ Icc u.b 1 := ⟨l,m.trans (by norm_num)⟩
  have R : |mask u.b (t-s)| ≤ 0.105 := by
    rw [abs_of_nonneg (mask_pos ..),mask,indicator_of_mem e,Borel.weight]
    linarith only [exp_le_exp.mpr (show 4*(t-s-u.b) ≤ 4*0.16 by linarith only [B,m]),
      Wide.br1600.up.2]
  obtain ⟨_,S⟩ := d.stationary
  change |u.Y.val (t-s)| + 1.3 * |mask u.b (t-s)*u.p (t-s)| ≤ _
  rw [abs_mul]
  linarith only [F,(y_bounds d).size _ e,
    mul_le_mul R (S.p_top d.variation (t-s)) (abs_nonneg _) (by norm_num)]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.double_toll
#check @Reserve.toll_zero
#check @Reserve.toll_cap
#print axioms Reserve.double_toll
#print axioms Reserve.toll_zero
#print axioms Reserve.toll_cap
