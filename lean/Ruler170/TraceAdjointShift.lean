module

public import Ruler170.TraceAdjointBounds

/-!
# Translation through the jump at the right endpoint

On the entire line a translate of the primal density has the same
integral. Its decrease is supported on just one closed strip.
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary.Solution

def strip (l u c : ℝ) : ℝ → ℝ := (Icc l u).indicator (fun _ ↦ c)

theorem strip_int (l u c : ℝ) : Integrable (strip l u c) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_ne_top)

theorem strip_eval {l u : ℝ} (e : l ≤ u) (c : ℝ) :
    (∫ t, strip l u c t) = (u-l)*c := by
  rw [strip,integral_indicator measurableSet_Icc,setIntegral_const,volume_real_Icc_of_le e,
    smul_eq_mul]

theorem strip_pos {l u c : ℝ} (hc : 0 ≤ c) (t : ℝ) : 0 ≤ strip l u c t :=
  indicator_nonneg (fun _ _ ↦ hc) t

variable {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w)
include S

theorem shift_down {x y : ℝ} (e : x ≤ y) (t : ℝ) :
    |h (t+y)-h (t+x)| ≤ h (t+y)-h (t+x) + strip (1-y) (1-x) 3.2 t := by
  rcases le_or_gt (t+y) 1 with l|l
  · have g := S.1.monotone (show t+x ∈ Iic 1 from (add_le_add_right e t).trans l) l
      (add_le_add_right e t)
    rw [abs_of_nonneg (sub_nonneg.mpr g)]
    exact le_add_of_nonneg_right (strip_pos (by norm_num) t)
  rw [S.1.off _ (fun u ↦ l.not_ge u.2)]
  rcases le_or_gt (t+x) 1 with r|r
  · rw [strip,indicator_of_mem (show t ∈ Icc (1-y) (1-x) from
      ⟨by linarith only [l],by linarith only [r]⟩),zero_sub,abs_neg,
      abs_of_nonneg (S.1.nonneg _)]
    linarith only [S.h_top (t+x)]
  rw [S.1.off _ (fun u ↦ r.not_ge u.2),sub_zero,abs_zero,zero_add]
  exact strip_pos (by norm_num) t

theorem shift_size {x y : ℝ} (e : x ≤ y) :
    size (fun t ↦ h (t+y)-h (t+x)) ≤ 3.2*(y-x) := by
  have E := S.1.integrable.comp_add_right y
  have F := S.1.integrable.comp_add_right x
  have D : Integrable (fun t ↦ h (t+y)-h (t+x)) := E.sub F
  refine (integral_mono D.abs (D.add (strip_int _ _ _)) (S.shift_down e)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add D (strip_int _ _ _),integral_sub E F,integral_add_right_eq_self,
    integral_add_right_eq_self,strip_eval (sub_le_sub_left e 1)]
  ring

theorem corr_step {v : ℝ → ℝ} {s K : ℝ} (V : Piece s v) (hv : ∀ t, |v t| ≤ K)
    {x y : ℝ} (e : x ≤ y) : |corr v h y-corr v h x| ≤ K*(3.2*(y-x)) := by
  have D : Integrable (fun t ↦ h (t+y)-h (t+x)) :=
    (S.1.integrable.comp_add_right y).sub (S.1.integrable.comp_add_right x)
  have E : corr v h y-corr v h x = pair v (fun t ↦ h (t+y)-h (t+x)) := by
    unfold corr pair
    rw [← integral_sub (V.product S.1.integrable y) (V.product S.1.integrable x)]
    simp only [mul_sub]
  rw [E]
  exact (pair_right D hv).trans (mul_le_mul_of_nonneg_left (S.shift_size e)
    ((abs_nonneg _).trans (hv 0)))

theorem step_corr {v : ℝ → ℝ} {s K : ℝ} (V : Piece s v) (hv : ∀ t, |v t| ≤ K)
    {x y : ℝ} (e : x ≤ y) : |corr h v y-corr h v x| ≤ K*(3.2*(y-x)) := by
  rw [abs_sub_comm,S.1.piece.corr_flip V,S.1.piece.corr_flip V]
  simpa only [neg_sub_neg] using S.corr_step V hv (neg_le_neg e)

theorem h_step {x y : ℝ} (l : b ≤ x) (e : x ≤ y) (r : y ≤ 1) :
    |h y-h x| ≤ 8.2*(y-x) := by
  have K : ∀ t, |h t| ≤ 1.6 := fun t ↦ by
    rw [abs_of_nonneg (S.1.nonneg t)]
    exact S.h_top t
  have z : a*(h y-h x) = corr h h x - corr h h y := by
    have X : a*h x+corr h h x = 1 := S.1.eqn x ⟨l,e.trans r⟩
    have Y : a*h y+corr h h y = 1 := S.1.eqn y ⟨l.trans e,r⟩
    linarith only [X,Y]
  have u := S.corr_step S.1.piece K e
  rw [abs_sub_comm,← z,abs_mul,abs_of_pos S.1.atom_pos] at u
  have A := mul_le_mul_of_nonneg_right (Enclose.verified_residuals.narrow.toTables.narrow S).1
    (abs_nonneg (h y-h x))
  linarith only [A,u,e]

theorem symm_front {v : ℝ → ℝ} (V : Piece b v) {t : ℝ} (e : t < 2*b) :
    symm v h t = corr v h t := by
  unfold symm corr
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  by_cases u : x ∈ Icc b 1
  · rw [S.1.off (t-x) (fun d ↦ by linarith only [d.1,e,u.1]),zero_add,add_comm t]
  rw [V.off x u,zero_mul,zero_mul]

end Ruler170.Stationary.Solution
open Ruler170.Stationary.Solution
#check @corr_step
#print axioms shift_size
#print axioms corr_step
#print axioms step_corr
#print axioms h_step
#print axioms symm_front
