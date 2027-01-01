module

public import Ruler170.TreeObjectives
public import Ruler170.TreeTargets

/-!
# Reading a moment bound without assuming continuity at a cut

The linear and quadratic tests may use an interval wider than
[0,1/20). The two stored coefficients of the negative quadratic
are exact dyadics, not the decimal centre of the printed leaf.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Branches.Trees
open Ruler170.Borel Harmonic Bernstein

open Ruler170.Localization Ruler170.Reduction

def polynomial (r u v w : ℝ) : Test :=
  ⟨(Ico 0 r).indicator (fun x ↦ u + v*x + w*x^2),⟨by
    exact Measurable.indicator (by fun_prop) measurableSet_Ico,by
    obtain ⟨M,h⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0:ℝ) r) (f := fun x ↦ u + v*x + w*x^2) (by fun_prop)
    refine ⟨max M 0,fun x ↦ ?_⟩
    by_cases a : x ∈ Ico (0:ℝ) r
    · rw [indicator_of_mem a,← Real.norm_eq_abs]
      exact (h _ ⟨a.1,a.2.le⟩).trans (le_max_left ..)
    rw [indicator_of_notMem a,abs_zero]
    exact le_max_right ..⟩⟩

theorem poly_objective {r : ℝ} (h : r < 1) (u v w : ℝ) : Objective (polynomial r u v w) :=
  .quadratic h u v w rfl

structure Pick where
  d3 : ℝ
  d4 : ℝ
  d5 : ℝ
  r : ℝ
  s : ℝ
  u : ℝ
  v : ℝ

namespace Pick
variable {L : Leaf} {k : Pick}

structure Fits (k : Pick) (L : Leaf) : Prop where
  w3 : k.d3 ∈ Icc (0.16:ℝ) 1
  w4 : k.d4 ∈ Icc (0.16:ℝ) 1
  w5 : k.d5 ∈ Icc (0.16:ℝ) 1
  line : k.r ∈ Ico (1/20:ℝ) 1
  quad : k.s ∈ Ico (1/20:ℝ) 1
  const : |k.u+L.pos^2| ≤ 1/10^16
  slope : |k.v-2*L.pos| ≤ 1/10^16

theorem Fits.linear (p : k.Fits L) (x : ℝ) :
    (polynomial k.r 0 (-1) 0).val x ≤ -first.val x := by
  change (Ico 0 k.r).indicator (fun x ↦ 0 + -1*x + 0*x^2) x ≤
    -(Ico (0:ℝ) (1/20)).indicator id x
  by_cases a : x ∈ Ico (0:ℝ) (1/20)
  · have b : x ∈ Ico 0 k.r := ⟨a.1,a.2.trans_le p.line.1⟩
    rw [indicator_of_mem a,indicator_of_mem b,id]
    linarith
  rw [indicator_of_notMem a]
  by_cases b : x ∈ Ico 0 k.r
  · rw [indicator_of_mem b]
    linarith [b.1]
  rw [indicator_of_notMem b,neg_zero]

theorem Fits.correction (p : k.Fits L) (x : ℝ) (a : x ∈ Ico 0 k.s) :
    k.u+k.v*x+(-1)*x^2 ≤ -(x-L.pos)^2 + 2/10^16 := by
  have E := (abs_le.mp p.const).2
  have F := mul_le_mul_of_nonneg_right (abs_le.mp p.slope).2 a.1
  linarith only [E,F,a.2.trans p.quad.2]

theorem Fits.second (p : k.Fits L) (x : ℝ) :
    (polynomial k.s k.u k.v (-1)).val x ≤ -(square L.pos).val x + 2/10^16 := by
  change (Ico 0 k.s).indicator (fun x ↦ k.u + k.v*x + -1*x^2) x ≤
    -(Ico (0:ℝ) (1/20)).indicator (fun x ↦ (x-L.pos)^2) x + 2/10^16
  by_cases a : x ∈ Ico (0:ℝ) (1/20)
  · have b : x ∈ Ico 0 k.s := ⟨a.1,a.2.trans_le p.quad.1⟩
    rw [indicator_of_mem a,indicator_of_mem b]
    exact p.correction x b
  rw [indicator_of_notMem a]
  by_cases b : x ∈ Ico 0 k.s
  · rw [indicator_of_mem b]
    linarith only [p.correction x b,sq_nonneg (x-L.pos)]
  rw [indicator_of_notMem b]
  norm_num

end Pick

theorem transfer {μ : Measure ℝ} [IsFiniteMeasure μ] {f g : Test} {e : ℝ}
    (c : μ.real univ ≤ 2) (h : ∀ x, f.val x ≤ -g.val x + e) (l : 0 ≤ e) :
    action μ g ≤ 2*e - action μ f := by
  have a : (∫ x, f.val x ∂μ) ≤ ∫ x, -g.val x + e ∂μ :=
    integral_mono ((good f).integrable _) (((good g).integrable _).neg.add (integrable_const _)) h
  have hi : Integrable (fun x ↦ -g.val x) μ := ((good g).integrable _).neg
  rw [integral_add hi (integrable_const e),integral_neg,integral_const,
    smul_eq_mul] at a
  change (∫ x, g.val x ∂μ) ≤ 2*e - ∫ x, f.val x ∂μ
  linarith only [a,mul_le_mul_of_nonneg_right c l]

end Ruler170.Branches.Trees
#print axioms Ruler170.Branches.Trees.Pick.Fits.second
