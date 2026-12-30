module

public import Ruler170.TraceResponseLoad
public import Ruler170.TraceResponseSource

/-! Traslado del residuo de la respuesta desde el corte racional. -/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary.Solution
open Ruler170.Enclose Ruler170.Borel
variable {a b : ℝ} {h w p : ℝ → ℝ} (S : Solution a b h w)
open Ruler170.Wirtinger Ruler170.Wirtinger.Trace

/-- Ésta es una prueba sobre las tablas fijas. No presupone la respuesta.
    La norma se toma sobre la tabla unilateral extendida por cero. -/
structure TrialCore (T : ℝ → ℝ) : Prop where
  piece : Piece b₀ T
  height : ∀ t, |T t| ≤ 6
  residual : ∀ t ∈ Icc b₀ 1, |adj a₀ Exact.Short.seed.val T t -
    dual.val t - symm dual.val slope.val t| ≤ 2e-14

def TrialCore.table {T : ℝ → ℝ} (q : TrialCore T) : Test := ⟨T,q.piece.meas,q.piece.bdd⟩

variable {T : ℝ → ℝ} (V : Piece b₀ T) (B : ∀ t, |T t| ≤ 6)
include S V B

theorem trial_freeze {t : ℝ} (ht : t ∈ Icc b 1) :
    |adj a h (padded b T (T b₀)) t - adj a h (padded b T (T b₀)) (max b₀ t)| ≤ 4.54e-38 := by
  rcases le_or_gt b₀ t with e|e
  · rw [max_eq_right e,sub_self,abs_zero]; norm_num
  have W := Pad.piece V b (T b₀)
  have f := S.freeze_info ht
  have z : b₀ < 2*b := by linarith only [(axis_bounds centre_mem).2,(axis_bounds S.1.start).1]
  have C := S.corr_step W (Pad.height B (B b₀)) e.le
  rw [max_eq_left e.le] at f
  rw [max_eq_left e.le,adj,adj,frozen ht,frozen f.2.1,max_self,max_eq_left e.le,
    S.symm_front W (e.trans z),S.symm_front W z,add_sub_add_left_eq_sub,abs_sub_comm]
  linarith only [C,f.2.2]

theorem trial_common {t : ℝ} (ht : t ∈ Icc b₀ 1) :
    |adj a h (padded b T (T b₀)) t - adj a₀ Exact.Short.seed.val T t| ≤ 1.61e-37 := by
  have L := verified_residuals.narrow.toTables
  have W := Pad.piece V b (T b₀)
  have Q : ∀ t, |padded b T (T b₀) t| ≤ 6 := Pad.height B (B b₀)
  have H := W.size_le S.1.start (by norm_num) Q
  have A := adj_change S.1.piece L.primal W S.atom_close S.primal_close Q t
  have D := Pad.dual_difference (axis_left centre_mem L.primal)
    (axis_left centre_mem V) (axis_left S.1.start W) L.mesh.height t
  have C := S.pad_cost V B
  have eq : padded b T (T b₀) t = T t := by
    have le := (sub_pos.mp (L.arc.locate S).2.2.1).le
    rw [frozen (show t ∈ Icc b 1 from ⟨le.trans ht.1,ht.2⟩),max_eq_right ht.1]
  unfold adj at A ⊢
  rw [eq] at A ⊢
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp A,abs_le.mp D,C,H]

omit V B
variable (P : Variation a b h p) (q : TrialCore T)
include P q

theorem frozen_residual (t : ℝ) (ht : t ∈ Icc b 1) :
    |adj a h (padded b T (T b₀)) t - (S.responseLoad P).val t| ≤
      2e-14 + 5.041e-31 := by
  have u := (S.freeze_info ht).1
  have A := S.trial_freeze q.piece q.height ht
  have D := S.trial_common q.piece q.height u
  have L := S.load_tables P t ht
  have C := q.residual _ u
  rw [S.responseLoad_eval P,abs_le]
  constructor <;> linarith only [abs_le.mp A,abs_le.mp D,abs_le.mp L,abs_le.mp C]

theorem answerY_close (t : ℝ) (ht : t ∈ Icc b 1) :
    |(S.answerY P).val t - T (max b₀ t)| ≤ 1e-13 := by
  have J := S.response_stability (S.answerY_ok P) (Pad.piece q.piece b (T b₀))
    (by norm_num) (S.frozen_residual P q) t ht
  rw [frozen ht] at J
  exact J.trans (by norm_num)

theorem answerY_table : ResponseTable (S.answerY P) q.table := by
  have H := (verified_residuals.narrow.toTables.arc.locate S).2.2
  refine ⟨fun x _ ↦ (q.height x).trans (by norm_num),fun x hx u ↦ ?_⟩
  change |(S.answerY P).val x - T x| ≤ _
  rcases lt_or_ge x b₀ with l|l
  · have p : x < b := by
      by_contra! h
      apply u
      unfold Pair.window Pair.ε
      exact ⟨by linarith only [H.2.1,h],by linarith only [l]⟩
    rw [(S.answerY_ok P).off _ (fun g ↦ p.not_ge g.1),q.piece.off _ (fun g ↦ l.not_ge g.1),
      sub_zero,abs_zero]
    norm_num
  have C := S.answerY_close P q x ⟨(sub_pos.mp H.1).le.trans l,hx.2⟩
  rwa [max_eq_right l] at C

end Ruler170.Stationary.Solution
open Ruler170.Stationary.Solution
#check @TrialCore.mk
#check @frozen_residual
#check @answerY_close
#check @answerY_table
#print axioms frozen_residual
#print axioms answerY_close
#print axioms answerY_table
