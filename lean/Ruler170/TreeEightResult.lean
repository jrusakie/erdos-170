module

public import Ruler170.TreeEight

/-!
# The value from eight local inequalities

An oriented leaf need only supply eight bounds for the same measure.
The source is common to every competitor and its reflection.
-/

@[expose] public section
open Real MeasureTheory Set
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Wirtinger.Trace SparseRulers Reduction

theorem PositiveProgram.at_reached {B : Source} (g : PositiveProgram B)
    {a b : ℝ} {h w : ℝ → ℝ} (S : Stationary.Solution a b h w)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ) (r : Localization.Reached μ)
    (x : 0 < μ {0.01}) : Dual.Certificate a b h μ := by
  obtain ⟨q,e,z⟩ := r
  have T := Enclose.verified_residuals.narrow.toTables
  obtain ⟨al,au,bl,bu⟩ := T.narrow S
  obtain ⟨p,V⟩ := (T.variation S.1).exists
  have d := z.core e hf al au bl bu
  have hi : 0 < initial μ := lt_of_lt_of_le (by norm_num) d.low
  let s : Setting := ⟨μ,inferInstance,hf.1,hi,a,b,h,w,p,S,V⟩
  have hv : 0 < s.V := variance_pos_of_atom hf hi x
  obtain ⟨k,P,A,L⟩ := g.families s.V ⟨hv,d.var_le.trans (by norm_num)⟩
  exact Line.core_certificate g.geometry g.model L A s rfl hf d

end Ruler170.Affine

namespace Erdos170
open Filter Ruler170 Ruler170.Exact Ruler170.PolynomialTrial Ruler170.Wirtinger.Trace
open Ruler170.Reduction Ruler170.Branches.Trees.RootArc

theorem erdos170.oriented_lower (loc : Localization.Oriented) {B : Source}
    (g : Affine.PositiveProgram B) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) := by
  apply lower_of_atoms
  intro μ fin hf left right
  apply erdos170.lower_of_orientation hf
  intro a b h w S cut
  rcases loc μ fin hf cut with c|c
  · exact Or.inl (g.at_reached S hf c left)
  exact Or.inr (g.at_reached S (reflect_feasible hf) c (reflect_atom right))

theorem erdos170.eight_lower (n : Nine) (l : Localization.AfterLeft)
    {B : Source} (g : Affine.PositiveProgram B) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) :=
  erdos170.oriented_lower (nine_oriented n l) g

theorem erdos170.eight_value (n : Nine) (l : Localization.AfterLeft)
    {B : Source} (g : Affine.PositiveProgram B) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.value_from_lower (erdos170.eight_lower n l g)

end Erdos170

#check @Ruler170.Affine.PositiveProgram.at_reached
#check @Erdos170.erdos170.oriented_lower
#check @Erdos170.erdos170.eight_lower
#check @Erdos170.erdos170.eight_value
#print axioms Ruler170.Affine.PositiveProgram.at_reached
#print axioms Erdos170.erdos170.oriented_lower
#print axioms Erdos170.erdos170.eight_lower
#print axioms Erdos170.erdos170.eight_value
