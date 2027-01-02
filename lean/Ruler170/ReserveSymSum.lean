module

public import Ruler170.ReserveToll

/-! La media doble de una cota cuadrática unilateral solo usa el segundo momento conjunto. -/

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

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem reflected (f : Test) (s : ℝ) :
    (∫ z, f.val (z+ -s) ∂u.law) = ∫ z, f.val (-(z+s)) ∂u.law := by
  have H : Good (fun z ↦ f.val (z+ -s)) :=
    (Borel.good f).comp (measurable_id.add measurable_const)
  rw [← flip_integ d.even H]
  exact integral_congr_ae (ae_of_all _ fun z ↦ congrArg f.val (by ring))

theorem sum_price (k : Tilt) (f : Test) {a c : ℝ}
    (h : ∀ t : ℝ, |t| ≤ 0.16 → f.val t + f.val (-t) ≤ a*t^2+c) :
    (∫ s, ∫ z, f.val (z+s) ∂u.law ∂k.K) ≤ (a*(moment k + 2*u.V)+c)/2 := by
  have J := upper_symmetric k.symm (sums_good u.law f)
    (k_int k (by fun_prop : Continuous (fun s : ℝ ↦ (a*(s^2+2*u.V)+c)/2))) (by
      filter_upwards [k.band] with s hs
      have I : Good (fun z ↦ f.val (z+s)) :=
        (Borel.good _).comp (measurable_id.add measurable_const)
      have R : Good (fun z ↦ f.val (-(z+s))) :=
        (Borel.good _).comp (measurable_id.add measurable_const).neg
      rw [reflected d,← integral_add (I.integrable _) (R.integrable _)]
      have E : (∫ z, f.val (z+s)+f.val (-(z+s)) ∂u.law) ≤ ∫ z, a*(z+s)^2+c ∂u.law := by
        refine integral_mono_ae ((I.add R).integrable _) (law_int d (by fun_prop)) ?_
        filter_upwards [d.support] with z hz
        exact h _ (abs_le.mpr ⟨by linarith only [hs.1,hz.1],by linarith only [hs.2,hz.2]⟩)
      have Q := tilted_quart d s a 0
      simp only [quart,zero_mul,add_zero] at Q
      rw [integral_add (law_int d (by fun_prop)) (integrable_const _),
        integral_const,d.mass,one_smul,Q] at E
      linarith only [E])
  rw [integral_div,integral_add (k_int k (by fun_prop)) (integrable_const _),
    integral_const,probReal_univ,one_smul,integral_const_mul,
    integral_add (k_int k (by fun_prop)) (integrable_const _),
    integral_const,probReal_univ,one_smul] at J
  exact J

theorem joint_price (k : Tilt) (r : X) (f : Test) {a c : ℝ}
    (h : ∀ t : ℝ, |t| ≤ 0.16 → (Borel.slice r f).val t + (Borel.slice r f).val (-t) ≤ a*t^2+c) :
    read (mean k.K (mean u.law f)) r ≤ (a*(moment k + 2*u.V)+c)/2 := by
  rw [read_mean]
  simp_rw [slice_mean]
  exact sum_price d k _ h

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.reflected
#check @Reserve.sum_price
#check @Reserve.joint_price
#print axioms Reserve.reflected
#print axioms Reserve.sum_price
#print axioms Reserve.joint_price
