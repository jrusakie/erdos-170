module

public import Ruler170.ReserveSeparate

/-! Integración de envolventes pares de grado cuatro para una ley y para su suma. -/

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

def ParityCap (f : Test) (r a b c : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) r, f.val t + f.val (-t) ≤ quart a b t + c

theorem ParityCap.side {f : Test} {r a b c : ℝ} (h : ParityCap f r a b c)
    {t : ℝ} (e : |t| ≤ r) : f.val t + f.val (-t) ≤ quart a b t + c := by
  rcases le_total 0 t with l|l
  · rw [abs_of_nonneg l] at e
    exact h t ⟨l,e⟩
  rw [abs_of_nonpos l] at e
  have E := h (-t) ⟨neg_nonneg.mpr l,e⟩
  simpa only [quart,neg_neg,neg_sq,show (-t)^4=t^4 by ring,add_comm (f.val (-t))] using E

theorem solo_price (k : Tilt) {f : Test} {a b c : ℝ} (h : ParityCap f 0.11 a b c) :
    (∫ s, f.val s ∂k.K) ≤ (a*moment k + b*mFour k.K + c)/2 := by
  have E := upper_symmetric k.symm (Borel.good f)
    (k_int k (show Continuous (fun s : ℝ ↦ (quart a b s+c)/2) by unfold quart; fun_prop))
    (by
      filter_upwards [k.band] with s hs
      linarith only [h.side (abs_le.mpr hs)])
  rw [integral_div,integral_add (k_int k (by unfold quart; fun_prop)) (integrable_const _),
      integral_const,probReal_univ,one_smul,k_quart] at E
  exact E

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem together_price (k : Tilt) {f : Test} {a b c : ℝ} (h : ParityCap f 0.16 a b c) :
    (∫ s, ∫ z, f.val (z+s) ∂u.law ∂k.K) ≤ (a*(moment k + 2*u.V) + b*sumFour u k + c)/2 := by
  have U : Integrable (fun s ↦ ((∫ z, quart a b (z+s) ∂u.law) + c)/2) k.K :=
    ((quart_outer d k a b).add (integrable_const _)).div_const _
  have J := upper_symmetric k.symm (sums_good u.law f) U (by
    filter_upwards [k.band] with s hs
    have I : Good (fun z ↦ f.val (z+s)) :=
      (Borel.good _).comp (measurable_id.add measurable_const)
    have R : Good (fun z ↦ f.val (-(z+s))) :=
      (Borel.good _).comp (measurable_id.add measurable_const).neg
    rw [reflected d,← integral_add (I.integrable _) (R.integrable _)]
    have E : (∫ z, f.val (z+s)+f.val (-(z+s)) ∂u.law) ≤ ∫ z, quart a b (z+s)+c ∂u.law := by
      refine integral_mono_ae ((I.add R).integrable _) (law_int d (by unfold quart; fun_prop)) ?_
      filter_upwards [d.support] with z hz
      exact h.side (abs_le.mpr ⟨by linarith only [hs.1,hz.1],by linarith only [hs.2,hz.2]⟩)
    rw [integral_add (law_int d (by unfold quart; fun_prop)) (integrable_const _),
        integral_const,d.mass,one_smul] at E
    linarith only [E])
  rwa [integral_div,integral_add (quart_outer d k a b) (integrable_const _),
    quart_sum d,integral_const,probReal_univ,one_smul] at J

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.solo_price
#check @Reserve.together_price
#print axioms Reserve.solo_price
#print axioms Reserve.together_price
