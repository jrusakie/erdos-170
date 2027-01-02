module

public import Ruler170.TreeTurnResult

/-!
# The two endpoint choices are incompatible

The product of two end windows fits inside a single positive lag window.
The far part of the folded excess has already been paid for at freq.
This also allows the positive phase to be reused after selecting the left.
-/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section
namespace Ruler170.Branches.Trees.RootArc
open Ruler170.Borel Harmonic SparseRulers Reduction Ruler170.Dual

variable {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)

theorem loss_far {x : ℝ} (h : x ∈ Icc (0.35:ℝ) 1) : 1 ≤ loss freq x := by
  rw [loss,le_sub_iff_add_le,add_le_iff_nonpos_right,score]
  apply cos_nonpos_of_pi_div_two_le_of_le
  · have a := mul_le_mul_of_nonneg_left h.1 freq_pos.le
    unfold freq at *
    linarith only [pi_lt_d6,a]
  have b := mul_le_mul_of_nonneg_left h.2 freq_pos.le
  unfold freq at *
  linarith only [pi_gt_d6,b]

include hf hc

theorem far_budget : (fold μ).real (Icc 0.35 1) ≤ 0.00230938358 := by
  have E := (mass_bounds hf hc).2.2.2.2.2
  rw [← closed_eval]
  apply le_trans _ E
  have hg : Good (closed 0.35 1).val := (closed 0.35 1).property
  apply integral_mono (hg.integrable _) ((good_loss freq).integrable _)
  intro x
  change (Icc (0.35:ℝ) 1).indicator (fun _ ↦ (1:ℝ)) x ≤ loss freq x
  by_cases h : x ∈ Icc (0.35:ℝ) 1
  · rw [indicator_of_mem h]; exact loss_far h
  rw [indicator_of_notMem h]
  exact loss_nonneg _ _

theorem opposite_windows {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b ≤ 0.65) :
    μ.real (Ico 0 a) * μ.real (Icc (1-b) 1) ≤ a+b + 0.00230938358/2 := by
  have u : 0.35 ≤ 1-a-b := by linarith only [e]
  have v : 1-a-b ≤ 1 := by linarith only [ha,hb]
  have t : μ.real (Ico 0 a) * μ.real (Icc (1-b) 1) ≤
      (correlation μ).real (Ioc (1-a-b) 1) := by
    rw [← measureReal_prod_prod,correlation,measureReal_def,measureReal_def,
      map_apply (by fun_prop) measurableSet_Ioc]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    rintro ⟨x,y⟩ ⟨⟨xl,xh⟩,⟨yl,yh⟩⟩
    change y-x ∈ Ioc (1-a-b) 1
    change 0 ≤ x at xl
    change x < a at xh
    change 1-b ≤ y at yl
    change y ≤ 1 at yh
    exact ⟨by linarith,by linarith⟩
  rw [lag_measure hf (by linarith only [u]) v le_rfl] at t
  have sub : Ioc (1-a-b) 1 ⊆ Icc (0.35:ℝ) 1 := fun _ h ↦ ⟨u.trans h.1.le,h.2⟩
  linarith only [t,(measureReal_mono sub).trans (far_budget hf hc)]

theorem opposite_cap (left : LeftMass μ) : μ.real (Icc 0.9 1) ≤ 0.40230938358 := by
  have t := opposite_windows hf hc (a := 0.1) (b := 0.1) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1:ℝ)-0.1 = 0.9 by norm_num] at t
  have h := mul_le_mul_of_nonneg_right left (show 0 ≤ μ.real (Icc 0.9 1) from measureReal_nonneg)
  linarith only [h,t]

theorem exclusive (left : LeftMass μ) : ¬RightMass μ := by
  intro r
  rw [RightMass,show (1:ℝ)-0.1 = 0.9 by norm_num] at r
  linarith only [r,(measureReal_mono Ioc_subset_Icc_self).trans (opposite_cap hf hc left)]

theorem side : LeftMass μ ↔ sector μ tone (π/2) (π/2) := by
  refine ⟨fun left ↦ ?_,left_of_sector hf hc⟩
  rcases positive_sector μ tone with s|s
  · exact s
  have cut : ((reflect μ).real (Icc 0 1))^2 ≤ 2.43677664 := by
    rw [mass_reflect]
    exact hc
  exact (exclusive hf hc left ((exchange μ).mpr
    (left_of_sector (reflect_feasible hf) cut s))).elim

theorem left_phase (left : LeftMass μ) :
    ∃ x ∈ Icc (1.241:ℝ) 2.82, phase μ tone x := by
  obtain ⟨x,hx,t⟩ := (side hf hc).mp left
  exact ⟨x,angle_of_phase hf hc hx t,hx⟩

end Ruler170.Branches.Trees.RootArc
open Ruler170.Branches.Trees.RootArc
#check @opposite_windows
#check @side
#print axioms far_budget
#print axioms exclusive
#print axioms left_phase
