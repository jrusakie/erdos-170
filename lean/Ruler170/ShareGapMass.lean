module

public import Ruler170.ShareSuprema

/-!
# Charging the gap to its larger point

The self-interaction uses an open interval. An atom on the diagonal
contributes zero. The same gap measure also acts on the excess.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

open Ruler170.Dual

variable {s : Setting} (w : Corners s) (k : Tilt) (t : ℝ)

def gapLoss := ceiling (loss w k) (Ioc 0 t) + (mean k.K w.W).val t

def mixedLoss := ceiling (loss w k) (Ioo (t-s.b) t) +
  ceiling (mean k.K w.W) (Ioo (t-s.b) t)

theorem gap_limit (s : Setting) (f : Test) {a : ℝ} (h : ∀ x ∈ Ioo (0:ℝ) s.b, -a ≤ f.val x) :
    -(s.γ*a) ≤ read f s.G := by
  have E : read (fixed (-a)) s.G ≤ read f s.G := by
    rw [Setting.G,(read _).map_smul,(read _).map_smul,smul_eq_mul,smul_eq_mul,evaluate,evaluate]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one s.a_pos.le)
    apply integral_mono_ae ((good _).integrable _) ((good _).integrable _)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact h x hx
  rw [read_fixed,s.total_G] at E
  linarith only [E]

theorem gap_mass (d : Localization.Data s.a s.b s.μ) (h : hill w) (a : t ∈ Ioo (0:ℝ) s.b) :
    -(s.γ * gapLoss w k t) ≤ (right s.G (s.tests d k w).g).val t -
      (right s.G (rising (s.tests d k w).W)).val t := by
  rw [← right_read,← right_read,← read_sub]
  apply gap_limit
  intro r hr
  change _ ≤ (mirrorAt t (s.tests d k w).g).val r -
    (mirrorAt t (rising (mean k.K w.W))).val r
  rw [mirrorAt_apply,mirrorAt_apply]
  have z : (mean k.K w.W).val 0 = 0 := k.zero w 0 ⟨by norm_num,by norm_num⟩
  have c := order w k h
  have T : t ∈ Icc (0:ℝ) s.b := ⟨a.1.le,a.2.le⟩
  change _ ≤ _ - (Ioi (0:ℝ)).indicator (mean k.K w.W).val (t-r)
  unfold gapLoss
  by_cases b : 0 < t-r
  · rw [indicator_of_mem b]
    have m : t-r ≤ t := sub_le_self _ hr.1.le
    have e := floor w k d (show t-r ∈ Ioc 0 t from ⟨b,m⟩)
    have g := c ⟨b.le,m.trans a.2.le⟩ T m
    linarith only [e,g]
  rw [indicator_of_notMem b,(s.tests d k w).g_zero _ (by linarith),sub_zero]
  have e := c (left_mem_Icc.mpr s.b_pos.le) T a.1.le
  linarith only [e,z,ceiling_pos (loss w k) (Ioc 0 t)]

theorem mixed_mass (d : Localization.Data s.a s.b s.μ) :
    -(s.γ * mixedLoss w k t) ≤ (right s.G (s.tests d k w).g).val t -
      (right s.G (mean k.K w.W)).val t := by
  rw [← right_read,← right_read,← read_sub]
  apply gap_limit
  intro r hr
  change _ ≤ (mirrorAt t (s.tests d k w).g).val r - (mirrorAt t (mean k.K w.W)).val r
  rw [mirrorAt_apply,mirrorAt_apply,mixedLoss]
  have e : t-r ∈ Ioo (t-s.b) t := ⟨sub_lt_sub_left hr.2 _,sub_lt_self _ hr.1⟩
  linarith only [floor w k d e,below (mean k.K w.W) e]

end Ruler170.Shares
#print axioms Ruler170.Shares.gap_mass
