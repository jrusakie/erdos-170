module

public import Ruler170.ReserveRamp

/-! Segundo momento conjunto y coste de la parte inicial de h. -/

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

theorem patch_eq (u : Front) (k : Tilt) :
    patchMean u k = ∫ s, ∫ z, (early u).val (z+s) ∂u.law ∂k.K := by
  rw [patchMean,prob,read_mean]
  simp_rw [slice_mean]
  rfl

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem floor_sum (k : Tilt) (f : Test) {a c : ℝ}
    (h : ∀ t : ℝ, |t| ≤ 0.16 → a*t^2+c ≤ f.val t + f.val (-t)) :
    (a*(moment k + 2*u.V)+c)/2 ≤ ∫ s, ∫ z, f.val (z+s) ∂u.law ∂k.K := by
  have E := sum_price d k (-f) (a := -a) (c := -c) (by
    intro t ht
    change -f.val t + -f.val (-t) ≤ _
    linarith only [h t ht])
  change (∫ s, ∫ z, -f.val (z+s) ∂u.law ∂k.K) ≤ _ at E
  simp only [integral_neg] at E
  linarith only [E]

theorem ramp_wide : Ramp u 0 4.1 0 := by
  obtain ⟨_,Q⟩ := d.stationary
  refine ⟨by norm_num,by norm_num,by norm_num,?_⟩
  intro x h
  have B := Wide.increment Q le_rfl h.1 (by linarith only [h.2,(begin_bound d).2])
  rw [Q.1.boundary,sub_zero] at B
  simpa only [zero_mul,sub_zero,add_zero] using And.intro (Q.1.nonneg x) B

variable {l r e : ℝ}

omit d in
theorem Ramp.both (R : Ramp u l r e) {t : ℝ} (q : |t| ≤ 0.16) :
    (l/2)*t^2 + -(e*0.16) ≤ (Reserve.early u).val t + (Reserve.early u).val (-t) ∧
    (Reserve.early u).val t + (Reserve.early u).val (-t) ≤ (r/2)*t^2 + e*0.16 := by
  rcases le_total 0 t with p|p
  · rw [early_off _ p,add_zero]
    obtain ⟨L,H⟩ := R.early (t := t) ⟨p,(le_abs_self _).trans q⟩
    constructor <;> linarith only [L,H]
  have z := neg_nonneg.mpr p
  have F := early_off u z
  rw [neg_neg] at F
  rw [F,zero_add]
  obtain ⟨L,H⟩ := R.early (t := -t) ⟨z,(neg_le_abs _).trans q⟩
  constructor <;> linarith only [L,H]

theorem patch_bounds (R : Ramp u l r e) (k : Tilt) :
    l/4*(moment k + 2*u.V) - 0.08*e ≤ patchMean u k ∧
    patchMean u k ≤ r/4*(moment k + 2*u.V) + 0.08*e := by
  rw [patch_eq]
  constructor
  · apply le_trans _ (floor_sum d k (early u) (fun _ q ↦ (R.both q).1))
    exact le_of_eq (by ring)
  exact (sum_price d k (early u) (fun _ q ↦ (R.both q).2)).trans_eq (by ring)

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.floor_sum
#check @Reserve.ramp_wide
#check @Reserve.patch_bounds
#print axioms Reserve.floor_sum
#print axioms Reserve.ramp_wide
#print axioms Reserve.patch_bounds
