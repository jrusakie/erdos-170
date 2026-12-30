module

public import Ruler170.TraceResponseTail

/-! De dos residuos y cotas de un test a la fuente exacta y la tabla con corte racional. -/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary.Solution
open Ruler170.Enclose Ruler170.Borel
variable {a b : ℝ} {h w p : ℝ → ℝ} (S : Solution a b h w)
open Ruler170.Wirtinger Ruler170.Wirtinger.Trace Ruler170.Shares

/-- El ensayo Q conserva a la derecha los valores que se usarán en la malla.
    Su prolongación y su restricción real se cortan en b, la tabla en b₀. -/
structure TrialY (F Q : Test) (E δ : ℝ) : Prop where
  inner_nonneg : 0 ≤ E
  tail_nonneg : 0 ≤ δ
  tol : 4.984 * E ≤ 1e-13
  inside : ∀ t ∈ Icc b 1, |adj a h (responseCut b 1 Q).val t - F.val t| ≤ E
  outside : ∀ t ∈ Icc 1 1.2,
    |a * Q.val t + (S.stencil (responseCut b 1.2 Q)).val t - F.val t| ≤ δ
  early : ∀ t ∈ Icc b 0.27, Q.val t + 4.984*E ≤ 3.7
  size : ∀ t ∈ Icc b 1, |Q.val t| + 4.984*E ≤ 7
  tail : ∀ t ∈ Icc 1 1.2, |Q.val t| + (2.25*(4.984*E) + 4*δ) ≤ 9

variable {F Q Y : Test} {E δ : ℝ} (d : S.Responds F Y) (c : S.TrialY F Q E δ)
include d c

theorem trial_close (t : ℝ) (ht : t ∈ Icc b 1) : |Y.val t - Q.val t| ≤ 4.984*E := by
  have B := S.response_stability d (responseCut_piece b Q) c.inner_nonneg c.inside t ht
  rwa [responseCut_at _ ht] at B

theorem trial_tail (t : ℝ) (ht : t ∈ Icc 1 1.2) :
    |Y.val t - Q.val t| ≤ 2.25*(4.984*E) + 4*δ := by
  have k : t ∈ Icc b 1.2 := ⟨(axis_one S.1.start).trans ht.1,ht.2⟩
  have T := S.tail_stability d (Z := responseCut b 1.2 Q)
    (fun x hx ↦ responseCut_off _ (fun h ↦ hx.not_ge h.1))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4.984) c.inner_nonneg) c.tail_nonneg
    (fun x hx ↦ by
      rw [responseCut_at _ (show x ∈ Icc b 1.2 from ⟨hx.1,hx.2.trans (by norm_num)⟩)]
      exact S.trial_close d c x hx)
    (fun x hx ↦ by
      rw [responseCut_at _ (show x ∈ Icc b 1.2 from ⟨(axis_one S.1.start).trans hx.1,hx.2⟩)]
      exact c.outside x hx) t k
  rwa [responseCut_at _ k] at T

theorem trial_bounds : ResponseBounds b Y := by
  refine ⟨fun x l ↦ d.off x (fun e ↦ l.not_ge e.1),fun x h ↦ ?_,fun x h ↦ ?_,fun x h ↦ ?_⟩
  · have H := S.trial_close d c x ⟨h.1,h.2.trans (by norm_num)⟩
    linarith only [c.early x h,(abs_le.mp H).2]
  · linarith only [abs_sub_abs_le_abs_sub (Y.val x) (Q.val x),S.trial_close d c x h,c.size x h]
  linarith only [abs_sub_abs_le_abs_sub (Y.val x) (Q.val x),S.trial_tail d c x h,c.tail x h]

theorem trial_table : ResponseTable Y (responseCut b₀ 1 Q) := by
  have e := (verified_residuals.narrow.toTables.arc.locate S).2.2
  have s := (sub_pos.mp e.1).le
  refine ⟨fun x hx ↦ ?_,fun x hx u ↦ ?_⟩
  · by_cases k : x ∈ Icc b₀ 1
    · rw [responseCut_at Q k]
      linarith only [c.size x ⟨s.trans k.1,k.2⟩,c.inner_nonneg]
    rw [responseCut_off _ k,abs_zero]
    norm_num
  rcases lt_or_ge x b₀ with l|l
  · have p : x < b := by
      by_contra! h
      apply u
      unfold Pair.window Pair.ε
      exact ⟨by linarith only [e.2.1,h],by linarith only [l]⟩
    rw [d.off x (fun y ↦ p.not_ge y.1),responseCut_off _ (fun y ↦ l.not_ge y.1),sub_zero,abs_zero]
    norm_num
  rw [responseCut_at Q ⟨l,hx.2⟩]
  exact (S.trial_close d c x ⟨s.trans l,hx.2⟩).trans c.tol

theorem trial_fixed (A : Axes) : (S.fixedSource A Y (responseCut b₀ 1 Q)).FixedModel :=
  S.fixed_model (S.trial_bounds d c) (S.trial_table d c) A

end Ruler170.Stationary.Solution
open Ruler170.Stationary.Solution
#check @trial_bounds
#check @trial_table
#check @trial_fixed
#print axioms trial_bounds
#print axioms trial_table
#print axioms trial_fixed
