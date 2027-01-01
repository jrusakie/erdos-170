module

public import Ruler170.ShareBudget
public import Ruler170.WideBlocks

/-!
# Fixed projections in the two scalar comparisons

Both projections are computed on the same components for which the
finite matrix estimate is required.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Borel.Setting
open Ruler170.Spectral Ruler170.Shares

variable (s : Setting) (d : Localization.Data s.a s.b s.μ)
    {k : Tilt} {M : Factors} (w : Corners s) (A : Axes)

theorem charges_of_families (P : Grid) (B : Matches M k.H)
    (est : s.Estimates d w k M P (Shares.projected A.u (s.components M))
      (Shares.projected A.v (s.components M)))
    (f g : Family) (e : f.InGap (s.tests d k w) A (s.components M) s.fee)
    (r : g.InExcess (s.tests d k w) A (s.components M)) :
    s.Charges P d w k M (Shares.projected A.u (s.components M))
      (Shares.projected A.v (s.components M)) := by
  have E := s.power_eq d w B
  have a := from_gap _ _ _ (s.valid _) e
  have b := from_excess _ _ _ (s.valid _) r
  unfold Share.joint at a b
  rw [E] at a b
  exact ⟨projection_pos ..,projection_pos ..,est,a,b⟩

end Ruler170.Borel.Setting
#print axioms Ruler170.Borel.Setting.charges_of_families
