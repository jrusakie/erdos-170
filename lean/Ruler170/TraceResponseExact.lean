module

public import Ruler170.TraceResponseKernel

/-! Existencia, unicidad y estabilidad de la respuesta exacta para toda carga acotada. -/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary.Solution
open Ruler170.Enclose Ruler170.Borel
variable {a b : ℝ} {h w p : ℝ → ℝ} (S : Solution a b h w)

/-- La solución es puntual, también en b, 1 y 1.2. -/
structure Responds (F Y : Test) : Prop where
  off : ∀ t, t ∉ Icc b 1.2 → Y.val t = 0
  eqn : ∀ t ∈ Icc b 1.2, a*Y.val t + (S.stencil Y).val t = F.val t

variable {F Y Z : Test}

theorem responds_iff : S.Responds F Y ↔ S.responseStep F Y = Y := by
  constructor
  · intro h
    apply Subtype.ext
    funext x
    by_cases e : x ∈ Icc b 1.2
    · rw [S.responseStep_at _ _ e,div_eq_iff S.1.atom_pos.ne']
      linarith only [h.eqn x e]
    rw [responseStep,responseCut_off _ e,h.off x e]
  intro eq
  have E (x : ℝ) : (S.responseStep F Y).val x = Y.val x := by rw [eq]
  constructor
  · intro x hx
    rw [← E x,responseStep,responseCut_off _ hx]
  intro x hx
  have d := E x
  rw [S.responseStep_at _ _ hx,div_eq_iff S.1.atom_pos.ne'] at d
  linarith only [d]

theorem response_exists (F : Test) : ∃ Y : Test, S.Responds F Y := by
  have I := verified_residuals.narrow.toTables.multipliers.inv S.1
  obtain ⟨K,k⟩ := (Borel.good F).bdd
  obtain ⟨q,hq,e⟩ := I.onto F.val (Borel.good F).meas ⟨K,fun x _ ↦ k x⟩
  let Q : Test := ⟨q,hq.meas,hq.bdd⟩
  have start (x : ℝ) (hx : x ≤ 1) : (S.responseStep F Q).val x = Q.val x := by
    by_cases u : b ≤ x
    · rw [S.responseStep_at _ _ ⟨u,hx.trans (by norm_num)⟩,
        S.stencil_symm (Y := Q) hq,div_eq_iff S.1.atom_pos.ne']
      have z : a*Q.val x + symm Q.val h x = F.val x := e x ⟨u,hx⟩
      linarith only [z]
    rw [responseStep,responseCut_off _ (fun g ↦ u g.1)]
    exact (hq.off _ (fun g ↦ u g.1)).symm
  refine ⟨S.responseStep F (S.responseStep F Q), (S.responds_iff).mpr ?_⟩
  have next := S.responseStep_eq (F := F) le_rfl start
  have last := S.responseStep_eq (F := F) (le_add_of_nonneg_right S.1.start_pos.le) next
  apply Subtype.ext
  funext x
  by_cases hx : x ≤ 1.2
  · exact last x (by linarith only [hx,(axis_bounds S.1.start).1])
  have g : x ∉ Icc b 1.2 := fun z ↦ hx z.2
  change (responseCut b 1.2 _).val x = (responseCut b 1.2 _).val x
  rw [responseCut_off _ g,responseCut_off _ g]

theorem response_inner (d : S.Responds F Y) (t : ℝ) (ht : t ∈ Icc b 1) :
    adj a h (responseCut b 1 Y).val t = F.val t := by
  have u (x : ℝ) (hx : x ≤ 1) : (responseCut b 1 Y).val x = Y.val x := by
    by_cases y : b ≤ x
    · exact responseCut_at Y ⟨y,hx⟩
    rw [responseCut_off _ (fun e ↦ y e.1),d.off _ (fun e ↦ y e.1)]
  rw [adj,u _ ht.2,← S.stencil_symm (responseCut_piece b Y),
    S.stencil_eq le_rfl u ⟨ht.1,ht.2.trans (le_add_of_nonneg_right S.1.start_pos.le)⟩]
  exact d.eqn t ⟨ht.1,ht.2.trans (by norm_num)⟩

theorem response_stability (d : S.Responds F Y) {z : ℝ → ℝ} (hz : Piece b z)
    {E : ℝ} (he : 0 ≤ E) (r : ∀ t ∈ Icc b 1, |adj a h z t - F.val t| ≤ E)
    (x : ℝ) (hx : x ∈ Icc b 1) : |Y.val x - z x| ≤ 4.984 * E := by
  have V := responseCut_piece b Y
  have I := verified_residuals.narrow.toTables.multipliers.inv S.1
  have l := I.norm _ (V.sub hz) E he (fun t ht ↦ by
    rw [adj_sub S.1.piece V hz,S.response_inner d t ht,abs_sub_comm]
    exact r t ht) x
  rwa [Pi.sub_apply,responseCut_at _ hx] at l

theorem response_unique (d : S.Responds F Y) (e : S.Responds F Z) : Y = Z := by
  have start (x : ℝ) (hx : x ≤ 1) : Y.val x = Z.val x := by
    by_cases q : b ≤ x
    · have h := S.response_stability d (responseCut_piece b Z) (E := 0) le_rfl
        (fun t ht ↦ by rw [S.response_inner e t ht,sub_self,abs_zero]) x ⟨q,hx⟩
      rw [responseCut_at Z ⟨q,hx⟩,mul_zero,abs_nonpos_iff,sub_eq_zero] at h
      exact h
    rw [d.off x (fun v ↦ q v.1),e.off x (fun v ↦ q v.1)]
  have widen (r : ℝ) (hr : 1 ≤ r) (z : ∀ x ≤ r, Y.val x = Z.val x) :
      ∀ x ≤ r+b, Y.val x = Z.val x := by
    have H := S.responseStep_eq (F := F) hr z
    rwa [S.responds_iff.mp d,S.responds_iff.mp e] at H
  apply Subtype.ext
  funext x
  by_cases hx : x ≤ 1.2
  · exact widen (1+b) (le_add_of_nonneg_right S.1.start_pos.le) (widen 1 le_rfl start)
      x (by linarith only [hx,(axis_bounds S.1.start).1])
  rw [d.off x (fun v ↦ hx v.2),e.off x (fun v ↦ hx v.2)]

theorem unique_response (F : Test) : ∃! Y : Test, S.Responds F Y := by
  obtain ⟨Y,h⟩ := S.response_exists F
  exact ⟨Y,h,fun _ e ↦ S.response_unique e h⟩

end Ruler170.Stationary.Solution
open Ruler170.Stationary.Solution
#check @unique_response
#check @response_stability
#print axioms response_inner
#print axioms response_stability
#print axioms unique_response
