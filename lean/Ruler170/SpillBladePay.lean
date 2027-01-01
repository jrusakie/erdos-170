module

public import Ruler170.SpillWedge

/-! Integración de cotas cuadráticas para las dos orientaciones del núcleo. -/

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

theorem average_cap {k : Tilt} (L : Light k) (f : Test) {a c : ℝ} (p : 0 ≤ a)
    (h : ∀ z ∈ Icc (-0.11:ℝ) 0.11, f.val z + f.val (-z) ≤ a*z^2+c) :
    2*(∫ z, f.val z ∂k.K) ≤ a*0.00025+c := by
  have E := integral_map (μ := k.K) measurable_neg.aemeasurable
    (f := f.val) ((Borel.good f).meas.aestronglyMeasurable)
  rw [k.symm] at E
  have F : Integrable (fun z ↦ f.val (-z)) k.K :=
    ((Borel.good f).comp measurable_neg).integrable _
  have J := (square_int k).const_mul a
  have N := integral_mono_ae (((Borel.good f).integrable k.K).add F)
    (J.add (integrable_const c)) (k.band.mono h)
  change (∫ z, f.val z + f.val (-z) ∂k.K) ≤ ∫ z, a*z^2+c ∂k.K at N
  rw [integral_add ((Borel.good f).integrable k.K) F,← E,
    integral_add J (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul,
    ← two_mul] at N
  exact N.trans (add_le_add_left (mul_le_mul_of_nonneg_left L p) c)

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)
include d

theorem blade_budget {k : Tilt} (L : Light k) {t : ℝ} (ht : t ∈ Icc (0.30:ℝ) 0.35) :
    read (mean k.K (blade u t)) u.ref ≤ 0.02027 := by
  rw [mean,read_right,← read_left,evaluate]
  have E := average_cap L (Borel.slice u.ref (blade u t)) (a := 2.87) (c := 0.039809)
    (by norm_num) (by
      intro z hz
      have l : -0.11 ≤ -z := by linarith only [hz.2]
      linarith only [blade_pay d ht hz.1,blade_pay d ht l])
  linarith only [E]

theorem blade_floor {k : Tilt} (L : Light k) {t : ℝ} (ht : t ∈ Icc (0.30:ℝ) 0.35) :
    0.24873 ≤ floorAt u k t 0.00538 (blade u t) := by
  have e := (no_cut d k (t := t) ⟨ht.1,ht.2.trans (by norm_num)⟩).2 ht.2
  have a : mean k.K 0 = 0 := (Borel.slice (lift k.K)).map_zero
  rw [floorAt,a,show read 0 u.ref = 0 from u.ref.val.map_zero] at e
  rw [floorAt]
  linarith only [e,blade_budget d L ht]

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.average_cap
#check @Wide.blade_budget
#check @Wide.blade_floor
#print axioms Wide.average_cap
#print axioms Wide.blade_budget
#print axioms Wide.blade_floor
