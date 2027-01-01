module

public import Ruler170.FilterTilt

/-! Los dos productos de perfiles representan al filtro, también para tests continuos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Filtration
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact



theorem truncate_against {μ ν : Measure ℝ} (u : Shares.confined 0.055 μ) (v : Shares.confined 0.055 ν)
    (a : ℝ) (g : ℝ → ℝ) :
    against (tuned a μ) ν g =
      against (tuned a μ) ν ((Icc (-0.11) 0.11).indicator g) := by
  rw [Spectral.against,Spectral.against,tuned_apply,tuned_apply]
  apply integral_congr_ae
  filter_upwards [u] with x hx
  congr 1
  apply integral_congr_ae
  filter_upwards [v] with y hy
  exact (indicator_of_mem (show x-y ∈ Icc (-0.11:ℝ) 0.11 from
    ⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩) g).symm

theorem truncate_cross {m : Factor} (h : enclosed 0.055 m) (a : ℝ) (g : ℝ → ℝ) :
    Shares.cross (phased a m h) m g =
      Shares.cross (phased a m h) m ((Icc (-0.11) 0.11).indicator g) := by
  unfold Shares.cross phased
  dsimp only
  rw [truncate_against h.1 h.1 a g,truncate_against h.1 h.2 a g,
    truncate_against h.2 h.1 a g,truncate_against h.2 h.2 a g]

namespace Valid
variable {n : Pair} (s : Valid n)

theorem plain {g : ℝ → ℝ} (hg : Good g) :
    (∫ x, g x ∂s.filter.K) = ∑ i, (s.shape i).factor.pairing g := by
  rw [s.density.action _ hg]
  simp only [kernel,tilted_zero,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ ↦ Borel.product
    (corr_signal (s.shape i).regular (s.shape i).regular).first ⟨g,hg⟩)]
  exact Finset.sum_congr rfl fun i _ ↦
    (factor_corr (s.shape i).regular (s.shape i).regular ⟨g,hg⟩).symm

theorem mixed_good {g : ℝ → ℝ} (hg : Good g) :
    (∫ x, g x ∂s.filter.H) =
      ∑ i, Shares.cross (phased 4 (s.shape i).factor (s.shape i).fits) (s.shape i).factor g := by
  change (∫ x, g x ∂Borel.plus (kernel n 4)) = _
  rw [positive_action (kernel_signal s.shape _) s.sign hg]
  simp only [kernel,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ ↦ Borel.product
    (corr_signal (s.shape i).regular ((s.shape i).tilt 4)).first ⟨g,hg⟩)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(s.shape i).phase]
  exact (factor_corr (s.shape i).regular ((s.shape i).tilt 4) ⟨g,hg⟩).symm

def profiles : Profiles s.filter where
  width := 0.055
  nonneg := by norm_num
  cap := le_rfl
  N := fun i ↦ (s.shape i).factor
  fits := fun i ↦ (s.shape i).fits
  plain := fun _ h ↦ s.plain h
  mixed := by
    intro g hg
    rcases hg with h|h
    · exact s.mixed_good h
    have I : (∫ x, g x ∂s.filter.H) =
        ∫ x, (Icc (-0.11) 0.11).indicator g x ∂s.filter.H := by
      apply integral_congr_ae
      filter_upwards [s.filter.support] with x hx
      exact (indicator_of_mem hx g).symm
    rw [I,s.mixed_good (Shares.restricted h).good]
    exact Finset.sum_congr rfl fun i _ ↦ (truncate_cross (s.shape i).fits 4 g).symm

theorem even : s.profiles.Even := fun i ↦ (s.shape i).mirror

end Valid

end Filtration

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Filtration.Valid.plain
#check @Filtration.Valid.mixed_good
#check @Filtration.Valid.profiles
#check @Filtration.Valid.even
#print axioms Filtration.Valid.plain
#print axioms Filtration.Valid.mixed_good
#print axioms Filtration.Valid.profiles
#print axioms Filtration.Valid.even
