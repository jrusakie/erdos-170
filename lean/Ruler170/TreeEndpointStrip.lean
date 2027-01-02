module

public import Ruler170.TreeEndpointMargin

/-!
# Constraints on mass immediately beyond a left window

The first rectangle is open at its right edge. The second is closed.
Its entire mass, including atoms at either endpoint, contributes to
the positive part of the correlation. No absolute continuity is used.
-/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section
namespace Ruler170.Branches.Trees.RootArc
open Ruler170.Borel Harmonic SparseRulers Reduction Ruler170.Dual

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {x y a t : ℝ}

theorem strip_mass (hf : Feasible μ) (p : 0 ≤ t) (q : t ≤ x) (r : x ≤ y) (s : y ≤ 1) :
    μ.real (Ico 0 t) * μ.real (Icc x y) ≤ y - x + t + (fold μ).real (Ioc (x-t) y)/2 := by
  rw [show y-x+t = y-(x-t) by ring, ← lag_measure hf (sub_nonneg.mpr q)
    (by linarith only [p,r]) s, ← measureReal_prod_prod, correlation,
    measureReal_def, measureReal_def, map_apply (by fun_prop) measurableSet_Ioc]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  rintro ⟨u,v⟩ ⟨h,k⟩
  change u ∈ Ico 0 t at h
  change v ∈ Icc x y at k
  change v-u ∈ Ioc (x-t) y
  exact ⟨by linarith only [k.1,h.2], (sub_le_self v h.1).trans k.2⟩

theorem strip_linear (hf : Feasible μ) (p : 0 ≤ t) (q : t ≤ x) (r : x ≤ y) (s : y ≤ 1)
    {l U : ℝ} (ta : t ≤ a) (lo : l ≤ μ.real (Ico 0 a)) (hi : μ.real (Icc x y) ≤ U) :
    l * μ.real (Icc x y) ≤ y - x + t + (fold μ).real (Ioc (x-t) y)/2 +
      U * μ.real (Ico t a) := by
  have dj : Disjoint (Ico (0:ℝ) t) (Ico t a) :=
    disjoint_left.mpr fun _ L R ↦ L.2.not_ge R.1
  have E := measureReal_union (μ := μ) dj measurableSet_Ico
  rw [Ico_union_Ico_eq_Ico p ta] at E
  have H := mul_le_mul_of_nonneg_right (lo.trans_eq E)
    (show 0 ≤ μ.real (Icc x y) from measureReal_nonneg)
  linarith only [H, strip_mass hf p q r s,
    mul_le_mul_of_nonneg_right hi (show 0 ≤ μ.real (Ico t a) from measureReal_nonneg)]

theorem strip_right (hf : Feasible μ) (p : 0 < t) (q : t ≤ x) (r : x ≤ y) (s : y ≤ 1)
    {R : ℝ} (hi : μ.real (Ioc (1-t) 1) ≤ R) :
    t * μ.real (Icc x y) ≤ (y - x + t) * μ.real (Ioc (1-t) 1) +
      R * ((fold μ).real (Ioc (x-t) y)/2) := by
  have u := mul_le_mul_of_nonneg_right (Harmonic.ends hf p (q.trans (r.trans s)))
    (show 0 ≤ μ.real (Icc x y) from measureReal_nonneg)
  have v := mul_le_mul_of_nonneg_right (strip_mass hf p.le q r s)
    (show 0 ≤ μ.real (Ioc (1-t) 1) from measureReal_nonneg)
  have w := mul_le_mul_of_nonneg_right hi
    (div_nonneg (show 0 ≤ (fold μ).real (Ioc (x-t) y) from measureReal_nonneg)
      (by norm_num : (0:ℝ) ≤ 2))
  linarith only [u,v,w]

theorem loss_strip (h : x ∈ Icc (0.095:ℝ) 1) : 0.089 ≤ loss freq x := by
  rcases le_total 0.35 x with g|g
  · exact le_trans (by norm_num) (loss_far ⟨g,h.2⟩)
  have e : 0.2117 ≤ sin 0.2134 :=
    le_trans (by norm_num) (sin_ge_sub_cube (by norm_num))
  have a : cos (freq*x) ≤ cos (2*0.2134) := by
    apply cos_le_cos_of_nonneg_of_le_pi (by norm_num)
    · have b := mul_le_mul_of_nonneg_left g freq_pos.le
      unfold freq at *
      linarith only [pi_gt_d6,b]
    have b := mul_le_mul_of_nonneg_left h.1 freq_pos.le
    unfold freq at *
    linarith only [b]
  rw [cos_two_mul_eq_one_sub] at a
  unfold loss score
  linarith only [a,pow_le_pow_left₀ (by norm_num) e 2]

variable (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
include hf hc

theorem strip_budget : 0.089 * (fold μ).real (Icc 0.095 1) ≤ 0.00230938358 := by
  refine le_trans ?_ (mass_bounds hf hc).2.2.2.2.2
  rw [← closed_eval]
  change 0.089 * (∫ x, (closed 0.095 1).val x ∂fold μ) ≤ _
  rw [← integral_const_mul]
  have hg : Good (closed 0.095 1).val := (closed 0.095 1).property
  apply integral_mono ((hg.integrable _).const_mul _) ((good_loss freq).integrable _)
  intro x
  change 0.089 * (Icc (0.095:ℝ) 1).indicator (fun _ ↦ (1:ℝ)) x ≤ loss freq x
  by_cases h : x ∈ Icc (0.095:ℝ) 1
  · rw [indicator_of_mem h,mul_one]; exact loss_strip h
  rw [indicator_of_notMem h,mul_zero]
  exact loss_nonneg _ _

theorem edge_mass (l : 0.49 ≤ μ.real (Ico 0 0.005)) :
    μ.real (Icc 0.1 0.105) < 0.047 := by
  have z := strip_mass hf (t := 0.005) (x := 0.1) (y := 0.105)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have sub : Ioc ((0.1:ℝ)-0.005) 0.105 ⊆ Icc (0.095:ℝ) 1 :=
    fun _ h ↦ ⟨by linarith only [h.1],by linarith only [h.2]⟩
  linarith only [z, measureReal_mono (μ := fold μ) sub, strip_budget hf hc,
    mul_le_mul_of_nonneg_right l (show 0 ≤ μ.real (Icc 0.1 0.105) from measureReal_nonneg)]

end Ruler170.Branches.Trees.RootArc

open Ruler170.Branches.Trees.RootArc
#check @strip_linear
#check @strip_right
#check @edge_mass
#print axioms strip_linear
#print axioms strip_right
#print axioms edge_mass
