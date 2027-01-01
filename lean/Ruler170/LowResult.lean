module

public import Ruler170.LowProgram

/-!
# The value from localization and the two lower forms

The mass bound uses the dual decomposition and both payments directly.
The choice of orientation is needed only below the squared-mass cutoff.
-/

@[expose] public section
open Real MeasureTheory Measure Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Borel
open SparseRulers Reduction

/-- Keep the measure unchanged when passing from a leaf to a setting. -/
theorem certificate_of_located {a b : ℝ} {h w : ℝ → ℝ} (S : Stationary.Solution a b h w)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ) (hc : Localization.Located μ)
    (test : ∀ s : Setting, s.μ = μ → Feasible s.μ → Localization.Data s.a s.b s.μ →
      Dual.Certificate s.a s.b s.h s.μ) :
    Dual.Certificate a b h μ := by
  have T := Enclose.verified_residuals.narrow.toTables
  obtain ⟨al,au,bl,bu⟩ := T.narrow S
  obtain ⟨p,V⟩ := (T.variation S.1).exists
  obtain ⟨cm,L,hL,t⟩ := hc.bounds
  have d := Localization.from_leaf hf al au bl bu cm hL t
  have hi : 0 < initial μ := lt_of_lt_of_le (by norm_num) d.low
  let s : Setting := ⟨μ,inferInstance,hf.1,hi,a,b,h,w,p,S,V⟩
  exact test s rfl hf d

end Ruler170.Borel

namespace Ruler170.Affine.LowProgram
open Ruler170.Borel Ruler170.Wirtinger.Trace SparseRulers Reduction

theorem certificates {B : Source} (g : LowProgram B) (loc : LocalizationTest)
    {a b : ℝ} {h w : ℝ → ℝ} (S : Stationary.Solution a b h w) :
    Dual.Certificates a b h := by
  have bl := (Enclose.verified_residuals.narrow.toTables.narrow S).2.2.1
  refine ⟨by linarith only [bl],?_⟩
  intro μ fin hf cut
  rcases loc μ fin hf cut with c|c
  · exact Or.inl (certificate_of_located S hf c (fun s _ ↦ g.certificate s))
  exact Or.inr (certificate_of_located S (reflect_feasible hf) c (fun s _ ↦ g.certificate s))

end Ruler170.Affine.LowProgram

namespace Ruler170.Dual
open SparseRulers Reduction

variable {a b : ℝ} {h : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- Only the mass conclusion of the scalar assembly is needed. -/
theorem Certificate.mass_lower (p : Profile a b h) (hf : Feasible μ)
    (H : Certificate a b h μ) : a + (∫ t, h t) ≤ μ.real (Icc 0 1) := by
  obtain ⟨hl,hu,Y,s,C,q,x,y,B,G,E,hY,row,hq,hx,id,hB,hG,hE,_⟩ := H
  have hi : 0 < initial μ := lt_of_lt_of_le (by norm_num) hl
  obtain ⟨hg,hi',hn,he⟩ := average_properties hf hi hY
  refine (Assembly.from_estimates (w := μ.real (Icc 0 1)) (z := excessMass μ b) (G := G) (E := E)
    (mass_pos p) measureReal_nonneg row hu hq hx ?_ hB ?_ ?_).1
  · have pen := half hf p.start hg hi' hn he
    linarith only [Identity.assemble id,pen]
  · have hm : ((cross μ).restrict (Ioo 0 b)).real univ = initial μ * gap μ b := by
      rw [measureReal_restrict_apply_univ,gap_eq,mul_div_cancel₀ _ hi.ne']
    linarith only [Translation.gap hi hm hu hG]
  linarith only [Translation.excess hi hE]

theorem oriented_lower (p : Profile a b h) (hu : a + (∫ t, h t) ≤ 1.56101782110330)
    (hf : Feasible μ) (orient : (μ.real (Icc 0 1))^2 ≤ 2.43677664 →
      Certificate a b h μ ∨ Certificate a b h (reflect μ)) :
    a + (∫ t, h t) ≤ μ.real (Icc 0 1) := by
  by_cases cut : (μ.real (Icc 0 1))^2 ≤ 2.43677664
  · rcases orient cut with direct|rev
    · exact direct.mass_lower p hf
    exact (rev.mass_lower p (reflect_feasible hf)).trans_eq (mass_reflect μ)
  exact (Assembly.above_cutoff (mass_pos p) hu measureReal_nonneg (lt_of_not_ge cut)).le

end Ruler170.Dual

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.PolynomialTrial Ruler170.Wirtinger.Trace

theorem erdos170.lower_of_orientation {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hf : SparseRulers.Feasible μ)
    (orient : ∀ a b h w, Stationary.Solution a b h w →
      (μ.real (Icc 0 1))^2 ≤ 2.43677664 →
      Dual.Certificate a b h μ ∨ Dual.Certificate a b h (Reduction.reflect μ)) :
    Short.answer ≤ μ.real (Icc 0 1) := by
  have T := Enclose.verified_residuals.narrow.toTables
  obtain ⟨a,b,h,w,S,H⟩ := T.select.1
  have upper := T.arc.enclosure.2.1
  rw [H] at upper
  rw [Enclose.verified_residuals.answer_eq,H]
  exact Dual.oriented_lower S.1.profile upper hf (orient a b h w S)

theorem erdos170.low_lower (loc : Borel.LocalizationTest) {B : Source}
    (g : Affine.LowProgram B) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) := by
  intro μ fin hf
  exact erdos170.lower_of_orientation hf fun _ _ _ _ S ↦
    (g.certificates loc S).2 μ fin hf

theorem erdos170.value_from_lower
    (lower : ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1)) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ n : ℕ, |(Short.value n : ℝ) - erdos170.answer| < (1/2:ℝ)^n := by
  have lim := erdos170.candidate_limit_iff.mpr lower
  have eq : erdos170.answer = Short.answer := tendsto_nhds_unique erdos170 lim
  refine ⟨eq,lim,?_⟩
  rw [eq]
  exact erdos170.candidate.2.1

theorem erdos170.low_value (trees : Branches.Trees.Programs) {B : Source}
    (g : Affine.LowProgram B) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ n : ℕ, |(Short.value n : ℝ) - erdos170.answer| < (1/2:ℝ)^n :=
  erdos170.value_from_lower (erdos170.low_lower (fun _ _ hf cut ↦ trees.locate hf cut) g)

end Erdos170

#check @Ruler170.Borel.certificate_of_located
#check @Ruler170.Affine.LowProgram.certificates
#check @Ruler170.Dual.Certificate.mass_lower
#check @Ruler170.Dual.oriented_lower
#check @Erdos170.erdos170.lower_of_orientation
#check @Erdos170.erdos170.low_lower
#check @Erdos170.erdos170.value_from_lower
#check @Erdos170.erdos170.low_value
#print axioms Ruler170.Borel.certificate_of_located
#print axioms Ruler170.Affine.LowProgram.certificates
#print axioms Ruler170.Dual.Certificate.mass_lower
#print axioms Ruler170.Dual.oriented_lower
#print axioms Erdos170.erdos170.lower_of_orientation
#print axioms Erdos170.erdos170.low_lower
#print axioms Erdos170.erdos170.value_from_lower
#print axioms Erdos170.erdos170.low_value
