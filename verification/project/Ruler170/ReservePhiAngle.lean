module

public import Ruler170.ReservePhiModel

/-! Cotas del producto h⋆h con el desplazamiento del nudo. -/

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


open Jets Gap Gap.Curve

theorem PhiU.est {x : ℝ} (h : x ∈ Icc (0:ℝ) 0.3202) :
    phiRef x - 1 + 1.94*(x-b₀) - 0.07*max (x-b₀) 0 ≤ 1.1e-11 := by
  have E : edge PhiU.stopAt = 0.3202 := by norm_num [edge,PhiU.stopAt,B]
  have F := (abs_le.mp (box_extended (n := PhiU.stopAt) (m := PhiU.height)
    (by rw [E]; norm_num) PhiU.arithmetic PhiU.propagated PhiU.small PhiU.last x
    (by rwa [E]))).2
  change valAt (((Track.start hNeg).times (Track.start hPos)).plus (face (-1) 194 (-7))) x ≤ _ at F
  rw [val_plus,scalar_phi,face_eq _ _ _ h.1] at F
  norm_num [PhiU.height] at F
  linarith only [F]

theorem PhiL.est {x : ℝ} (h : x ∈ Icc (0:ℝ) 0.3202) :
    -1.1e-11 ≤ phiRef x - 1 + 1.4*(x-b₀) + 0.72*max (x-b₀) 0 := by
  have E : edge PhiL.stopAt = 0.3202 := by norm_num [edge,PhiL.stopAt,B]
  have F := (abs_le.mp (box_extended (n := PhiL.stopAt) (m := PhiL.height)
    (by rw [E]; norm_num) PhiL.arithmetic PhiL.propagated PhiL.small PhiL.last x
    (by rwa [E]))).1
  change _ ≤ valAt (((Track.start hNeg).times (Track.start hPos)).plus
    (face (-199999999999) 140 72)) x at F
  rw [val_plus,scalar_phi,face_eq _ _ _ h.1] at F
  norm_num [PhiL.height] at F
  linarith only [F]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem phi_close {x : ℝ} (p : x ≤ 1) :
    |Stationary.corr u.h u.h x - phiRef x| ≤ 2e-12 := by
  obtain ⟨_,Q⟩ := d.stationary
  exact (primal_entry Q).corr (primal_entry Q) p

theorem b_bracket : u.b < b₀ ∧ b₀-u.b < 2.36e-39 := by
  obtain ⟨_,Q⟩ := d.stationary
  have E := (verified_residuals.narrow.toTables.arc.locate Q).2.2
  exact ⟨sub_pos.mp E.1,E.2.1⟩

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.PhiU.est
#check @Reserve.PhiL.est
#check @Reserve.phi_close
#check @Reserve.b_bracket
#print axioms Reserve.PhiU.est
#print axioms Reserve.PhiL.est
#print axioms Reserve.phi_close
#print axioms Reserve.b_bracket
