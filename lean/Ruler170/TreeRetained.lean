module

public import Ruler170.TreeSource
public import Ruler170.TreeEdges
public import Ruler170.TreeShape

/-!
# Why all source terms have the required limits

Among the old rows only the actual inputs to this combination
are used. In particular no terminal objective must be carried
forward as a source for an unrelated dual bound.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Branches.Trees
open Ruler170.Borel Harmonic Bernstein

open Filter
open scoped Topology

def Stable (f g : Test) : Prop := FromBelow f ∧ FromBelow g

theorem Stable.left (t : ℝ) : Stable (left t) 0 :=
  ⟨left_source t,zero_source⟩

theorem Stable.up (l r : ℝ) : Stable (-closed l r) 0 :=
  ⟨closed_source l r,zero_source⟩

theorem Stable.waste (l r : ℝ) : Stable 0 (-closed l r) :=
  ⟨zero_source,closed_source l r⟩

theorem cone_safe {f : Test} (e : FromBelow f) {t : ℝ} (k : 0 ≤ t) (l r : ℝ) :
    FromBelow (f - t • closed l r) := by
  rw [sub_eq_add_neg,← smul_neg t (closed l r)]
  exact e.add ((closed_source l r).smul k)

theorem Source.stable {p : Schedule} {Γ : Context} {f g : Test} {b : ℝ}
    (j : Source p Γ f g b) (old : Fact.row f g b ∈ Γ → Stable f g) : Stable f g := by
  have cf : Continuous massOne.val := continuous_const
  have nn : FromBelow (-massOne) := smooth_source cf.neg
  cases j with
  | old h => exact old h
  | mass => exact ⟨smooth_source (Shape.mul _ cf),nn⟩
  | cap => exact ⟨zero_source,nn⟩
  | tangent q => exact ⟨smooth_source (Shape.mul _ cf),smooth_source cf⟩
  | disk =>
    exact ⟨smooth_source (Shape.mul _ (Shape.vector_cont ..)),smooth_source (Shape.wave_cont _)⟩
  | chord =>
    exact ⟨smooth_source (Shape.vector_cont ..),smooth_source (Shape.mul _ (Shape.wave_cont _))⟩
  | upper =>
    exact ⟨smooth_source (Shape.add (Shape.mul _ (Shape.vector_cont ..))
      (Shape.mul _ (Shape.vector_cont ..))),zero_source⟩
  | lower =>
    exact ⟨smooth_source (Shape.sub (Shape.mul _ (Shape.vector_cont ..))
      (Shape.mul _ (Shape.vector_cont ..))),zero_source⟩
  | ends _ _ _ a b => exact ⟨((left_source _).smul a).add ((right_source _).smul b),zero_source⟩
  | leftCone _ e _ => exact ⟨cone_safe (left_source _) e.2.2.2.2.2.1 _ _,zero_source⟩
  | rightCone _ e _ => exact ⟨cone_safe (right_source _) e.2.2.2.2.2.1 _ _,zero_source⟩
  | arch _ e _ =>
    exact ⟨smooth_source (Shape.mul _ (Shape.bell e.1)),smooth_source (Shape.mul _ (Shape.roof e.1))⟩
  | zeroLeft t => exact Stable.left t
  | zeroRight t => exact ⟨right_source t,zero_source⟩

end Ruler170.Branches.Trees
