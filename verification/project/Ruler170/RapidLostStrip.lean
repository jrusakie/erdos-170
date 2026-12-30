module

public import Ruler170.RapidPrimal

/-! A comparison function for the linear iteration. Its only jump in the
moving left strip is paid for in the integral norm. -/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Rapid.Construct
open Stationary Stationary.Solution Exact Enclose

variable {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w)
include S

theorem clip_bound (k : ℕ) (t : ℝ) : |Stationary.cut (right k) w t| ≤ 1.3 := by
  by_cases e : t ∈ Icc (right k:ℝ) 1
  · rw [Stationary.cut,indicator_of_mem e]
    exact (Control.w_inner S t).trans (by norm_num)
  rw [Stationary.cut,indicator_of_notMem e,abs_zero]
  norm_num

theorem clip_size (k : ℕ) :
    size (Stationary.cut (right k) w - w) ≤ 0.0000026*(1/2:ℝ)^k := by
  obtain ⟨le,gap,_⟩ := right_bounds S k
  have E (t : ℝ) : |(Stationary.cut (right k) w - w) t| ≤ strip b (right k) 1.3 t := by
    rw [Pi.sub_apply]
    by_cases g : t ∈ Icc (right k:ℝ) 1
    · rw [Stationary.cut,indicator_of_mem g,sub_self,abs_zero]
      exact strip_pos (by norm_num) _
    rw [Stationary.cut,indicator_of_notMem g,zero_sub,abs_neg]
    by_cases z : t ∈ Icc b 1
    · have l : t < (right k:ℝ) := lt_of_not_ge fun r ↦ g ⟨r,z.2⟩
      rw [strip,indicator_of_mem (show t ∈ Icc b (right k:ℝ) from ⟨z.1,l.le⟩)]
      exact (Control.w_inner S t).trans (by norm_num)
    rw [S.2.1.off _ z,abs_zero]
    exact strip_pos (by norm_num) _
  have P := (S.2.1.piece.cut_at (right k)).extend le
  have H := integral_mono (P.sub S.2.1.piece).integrable.abs (strip_int _ _ _) E
  rw [strip_eval le] at H
  exact H.trans (by linarith only [gap])

theorem clip_error (k : ℕ) (x : ℝ) (hx : x ∈ Icc (right k:ℝ) 1) :
    |adj (primal k).x (primal k).f.val (Stationary.cut (right k) w) x - 1| ≤
      0.00025*(1/2:ℝ)^k := by
  have le := (right_bounds S k).1
  have P := S.2.1.piece.cut_at (right k)
  have H := primal_error S k
  have X := adj_change (primal_residual k).piece S.1.piece P H.1 H.2 (clip_bound S k) x
  have Y := Pad.dual_difference S.1.piece S.2.1.piece (P.extend le) (fun t ↦ by
    rw [abs_of_nonneg (S.1.nonneg _)]
    exact S.h_top _) x
  have M := P.size_le (right_axis k) (by norm_num) (clip_bound S k)
  have F := mul_le_mul_of_nonneg_right M
    (show 0 ≤ 0.00006*(1/2:ℝ)^k + 0.00006*(1/2:ℝ)^k by positivity)
  have E : adj a h w x = 1 := S.2.1.eqn _ ⟨le.trans hx.1,hx.2⟩
  have at_x : Stationary.cut (right k) w x = w x := indicator_of_mem hx _
  unfold adj at X E ⊢
  rw [at_x] at X ⊢
  rw [abs_le]
  have pos : 0 < (1/2:ℝ)^k := by positivity
  constructor <;> linarith only [abs_le.mp X,abs_le.mp Y,E,F,clip_size S k,pos]

end Ruler170.Rapid.Construct
#print axioms Ruler170.Rapid.Construct.clip_error
