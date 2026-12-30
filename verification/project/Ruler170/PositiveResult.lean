module

public import Ruler170.LowResult
public import Ruler170.Trim

/-!
# Reduction to strictly positive variance for the value

Following the perturbation argument of report 2-3, add only the two
interior atoms. Feasibility already rules out a nonzero singleton as
the whole initial cluster. Localization is applied after the addition.
-/

@[expose] public section
open Real MeasureTheory Measure Set Filter
open scoped ENNReal NNReal Topology
noncomputable section

namespace Ruler170.Reduction
open SparseRulers

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- Every strict violation gives another at the midpoint of the two masses.
The perturbed measure has an interior atom in either orientation. -/
theorem perturb {C : ℝ} (hf : Feasible μ) (bad : μ.real (Icc 0 1) < C) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ Feasible ν ∧ 0 < ν {0.01} ∧ 0 < ν {0.99} ∧
      ν.real (Icc 0 1) = (μ.real (Icc 0 1) + C)/2 ∧ ν.real (Icc 0 1) < C := by
  let t : ℝ≥0 := ((C - μ.real (Icc 0 1))/4).toNNReal
  have et : (t : ℝ) = (C - μ.real (Icc 0 1))/4 :=
    Real.coe_toNNReal _ (by linarith only [bad])
  have ht : 0 < (t : ℝ) := by rw [et]; linarith only [bad]
  let ν := μ + (t • dirac (0.01 : ℝ) + t • dirac (0.99 : ℝ))
  have sub : μ ≤ ν := Measure.le_add_right le_rfl
  have mono := Bands.corr_mono sub
  rw [Dual.correlation_eq,Dual.correlation_eq] at mono
  have l : (0.01 : ℝ) ∈ Icc 0 1 := by norm_num
  have r : (0.99 : ℝ) ∈ Icc 0 1 := by norm_num
  have supp : ν (Icc 0 1)ᶜ = 0 := by
    simp [ν,hf.1,Measure.dirac_apply' _ measurableSet_Icc.compl,l,r]
  have at_point (x : ℝ) (le : t • dirac x ≤ ν) : 0 < ν {x} := by
    refine lt_of_lt_of_le ?_ (le {x})
    rw [smul_apply,dirac_apply_of_mem (mem_singleton x)]
    change (0 : ℝ≥0∞) < (t : ℝ≥0∞) * 1
    rw [mul_one,ENNReal.coe_pos]
    exact ht
  have one (x : ℝ) (h : x ∈ Icc 0 1) : (dirac x).real (Icc 0 1) = 1 := by
    rw [measureReal_def,dirac_apply_of_mem h,ENNReal.toReal_one]
  have mass : ν.real (Icc 0 1) = (μ.real (Icc 0 1) + C)/2 := by
    unfold ν
    rw [measureReal_add_apply,measureReal_add_apply,measureReal_nnreal_smul_apply,
      measureReal_nnreal_smul_apply,one _ l,one _ r,et]
    ring
  exact ⟨ν,inferInstance,⟨supp,hf.2.trans mono⟩,
    at_point _ (Measure.le_add_left (Measure.le_add_right le_rfl)),
    at_point _ (Measure.le_add_left (Measure.le_add_left le_rfl)),
    mass,by linarith only [bad,mass]⟩

theorem lower_of_atoms {C : ℝ}
    (lower : ∀ ν : Measure ℝ, IsFiniteMeasure ν → Feasible ν →
      0 < ν {0.01} → 0 < ν {0.99} → C ≤ ν.real (Icc 0 1)) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → Feasible μ → C ≤ μ.real (Icc 0 1) := by
  intro μ fin hf
  by_contra! bad
  obtain ⟨ν,i,f,l,r,_,lt⟩ := perturb hf bad
  exact lt.not_ge (lower ν i f l r)

omit [IsFiniteMeasure μ] in
theorem reflect_atom (x : 0 < μ {0.99}) : 0 < (reflect μ) {0.01} := by
  have pre : (fun t : ℝ ↦ 1-t) ⁻¹' ({0.01} : Set ℝ) = {0.99} := by
    ext t
    simp only [mem_preimage,mem_singleton_iff]
    constructor <;> intro h <;> linarith only [h]
  rw [reflect,map_apply (by fun_prop) (measurableSet_singleton _),pre]
  exact x

theorem variance_pos_of_atom (hf : Feasible μ) (hi : 0 < initial μ)
    (atom : 0 < μ {0.01}) : 0 < variance μ := by
  refine lt_of_le_of_ne (Windows.variance_nonneg μ) ?_
  intro e
  have ae := (ae_restrict_iff' measurableSet_Ico).mp (point_cluster hf hi e.symm)
  apply atom.ne'
  rw [← compl_compl ({0.01} : Set ℝ), ← mem_ae_iff]
  filter_upwards [ae] with x hx
  intro h
  have eq := mem_singleton_iff.mp h
  subst x
  exact (by norm_num : (0.01 : ℝ) ≠ 0) (hx (by norm_num))

end Ruler170.Reduction

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Shares Ruler170.Wirtinger.Trace SparseRulers Reduction

/-- The source is shared by all positive variances. At a fixed variance
the same profiles work on every admissible front. -/
structure PositiveProgram (B : Source) : Prop where
  geometry : B.plan.LowGeometry
  model : B.FixedModel
  families : ∀ v ∈ Ioc (0:ℝ) 0.0000163,
    ∃ (k : Tilt) (p : Profiles k), p.Admissible v ∧ Line B p v

theorem PositiveProgram.at_atom {B : Source} (g : PositiveProgram B)
    {a b : ℝ} {h w : ℝ → ℝ} (S : Stationary.Solution a b h w)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ) (c : Localization.Located μ)
    (x : 0 < μ {0.01}) : Dual.Certificate a b h μ := by
  apply certificate_of_located S hf c
  intro s eq hs d
  have hi : 0 < initial s.μ := lt_of_lt_of_le (by norm_num) d.low
  have atom : 0 < s.μ {0.01} := by rw [eq]; exact x
  have hv : 0 < s.V := variance_pos_of_atom hs hi atom
  obtain ⟨k,p,A,L⟩ := g.families s.V ⟨hv,d.var_le.trans (by norm_num)⟩
  exact L.low_certificate g.geometry g.model A s rfl hs d

end Ruler170.Affine

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.PolynomialTrial Ruler170.Wirtinger.Trace Ruler170.Reduction

theorem erdos170.positive_lower (loc : Borel.LocalizationTest) {B : Source}
    (g : Affine.PositiveProgram B) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) := by
  apply lower_of_atoms
  intro μ fin hf left right
  apply erdos170.lower_of_orientation hf
  intro a b h w S cut
  rcases loc μ fin hf cut with c|c
  · exact Or.inl (g.at_atom S hf c left)
  exact Or.inr (g.at_atom S (reflect_feasible hf) c (reflect_atom right))

theorem erdos170.positive_value (trees : Branches.Trees.Programs) {B : Source}
    (g : Affine.PositiveProgram B) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ n : ℕ, |(Short.value n : ℝ) - erdos170.answer| < (1/2:ℝ)^n :=
  erdos170.value_from_lower (erdos170.positive_lower (fun _ _ hf cut ↦ trees.locate hf cut) g)

end Erdos170

#check @Ruler170.Reduction.perturb
#check @Ruler170.Reduction.lower_of_atoms
#check @Ruler170.Reduction.reflect_atom
#check @Ruler170.Reduction.variance_pos_of_atom
#check @Ruler170.Affine.PositiveProgram.mk
#check @Ruler170.Affine.PositiveProgram.at_atom
#check @Erdos170.erdos170.positive_lower
#check @Erdos170.erdos170.positive_value
#print axioms Ruler170.Reduction.perturb
#print axioms Ruler170.Reduction.lower_of_atoms
#print axioms Ruler170.Reduction.reflect_atom
#print axioms Ruler170.Reduction.variance_pos_of_atom
#print axioms Ruler170.Affine.PositiveProgram.at_atom
#print axioms Erdos170.erdos170.positive_lower
#print axioms Erdos170.erdos170.positive_value
