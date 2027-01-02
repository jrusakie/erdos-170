module

public import Ruler170.AffineAtom

/-!
# Three explicit squared norms and one scalar inequality

The zero and positive cases have separate costs. All test functions
here are computed from the reference, the scalar parameters and the
initial difference law.
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

namespace Front
variable (u : Front) {k : Tilt} (p : Profiles k)

def balance (k : Tilt) :=
  target u.V u.β ≤ u.constant k - read u.shape (u.debt k) - negative (u.debt k) / u.A

structure Prices : Prop where
  ell : u.V ≠ 0 → Shares.power (contours p u.b u.loL u.hiL) ≤ (ellPrice u.V)^2
  center : u.V ≠ 0 → Shares.power (contours p u.b u.loA u.hiA) ≤ (linearPrice u.V)^2
  force : Shares.power (contours p u.b u.loF u.hiF) ≤ (forcePrice u.V)^2
  scalar : u.balance k

theorem Prices.certify {u : Front} {p : Profiles k} {B : Source}
    (d : Domain B u) (h : u.Prices p) : Certificate u p := by
  refine ⟨Or.inr ⟨u.pairL,(u.ell_eq k d.even d.mass).symm,?_⟩,
    Or.inr ⟨u.pairF,(u.force_eq k d.even).symm,h.force⟩,
    u.pairA.charge u.b k,Or.inr ⟨u.pairA,rfl,?_⟩,?_⟩
  · by_cases a : u.V = 0
    · exact (d.ell_free a p).trans_le (sq_nonneg _)
    exact h.ell a
  · by_cases a : u.V = 0
    · exact (d.center_free a p).trans_le (sq_nonneg _)
    exact h.center a
  · change Lower _ _ (u.debt k) _
    rw [lower_iff (show 0 < u.A from lt_of_lt_of_le (by norm_num) d.A.1)]
    have V := h.scalar
    unfold balance at V
    linarith only [V]

end Front
end Ruler170.Affine
#print axioms Ruler170.Affine.Front.Prices.certify
