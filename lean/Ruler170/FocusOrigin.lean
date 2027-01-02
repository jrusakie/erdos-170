module

public import Ruler170.FocusBegin
public import Ruler170.FocusInitialRays

/-! La página inicial vale para todo competidor marcado. Las cotas superiores
de ventanas se aplican mediante inclusión en el intervalo cerrado. -/

@[expose] public section
open Real MeasureTheory Measure Set
namespace Ruler170.Focus.Lite

open Ruler170.Harmonic Ruler170.Harmonic.Laplace Ruler170.Harmonic.Laplace.Extra
open Ruler170.Branches.Trees.Turn Localization.Drift Exact SparseRulers

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem init_bound (h : Sized μ) (k : ℕ) (u : k < 81) :
    (Focus.R:ℝ)*‖(col k).view μ‖ ≤ (initHigh k:ℝ) := by
  have b := List.all_eq_true.mp init_outer k (List.mem_range.mpr u)
  rw [outer,atCol_eq,refund_eq] at b
  refine Col.farther (m := -43677663780210) h.feasible ?_ b
  have x : (col k).shade μ ≤ (fold μ).real univ := by
    have e := integral_mono ((good_score (col k).rate).integrable (fold μ))
      (integrable_const (1:ℝ)) (fun y ↦ cos_le_one ((col k).rate*y))
    simpa [Col.shade] using e
  have y := h.side.2
  norm_num [Focus.remainder] at y
  push_cast
  linarith only [y,mul_le_mul_of_nonneg_left x rpos.le]

theorem init_windows (h : Marked Short.answer μ) (f : Fact) (g : f ∈ initNotes) :
    (f.value:ℝ) ≤ (Focus.C:ℝ)*Focus.Win.value μ f.w.raise := by
  simp only [initNotes,List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl
  · have a := third_raise h.feasible h.cut h.left
    norm_num [Win.raise,Focus.Win.value,prefixSet,closedAt,edge,Focus.C]
    linarith only [a]
  · have a := second_raise h.feasible h.cut h.left
    norm_num [Win.raise,Focus.Win.value,prefixSet,closedAt,edge,Focus.C]
    linarith only [a]
  · have a := fourth_raise h.feasible h.cut h.left
    have b := measureReal_mono (μ:=μ) (strip_large true 0 400)
    norm_num [edge] at b
    norm_num [Win.raise,Focus.Win.value,Focus.C]
    linarith only [a,b]
  · have a := bridge_all h.feasible h.cut h.left
    have b := measureReal_mono (μ:=μ) (strip_large true 400 640)
    norm_num [Spline.Ledger.Inside,tick,edge] at a b
    norm_num [Win.raise,Focus.Win.value,Focus.C]
    linarith only [a,b]

theorem from_notes (h : Sized μ) (L : List Fact)
    (e : ∀ f ∈ L, (f.value:ℝ) ≤ (Focus.C:ℝ)*Focus.Win.value μ f.w.raise) :
    Holds μ (upL (books L)) := by
  intro w
  induction L with
  | nil => exact h.baseline w
  | cons a t ih =>
    simp only [upL,books]
    split
    next k =>
      have s := e a (List.mem_cons_self ..)
      rwa [← k,raise_drop] at s
    exact ih fun f g ↦ e f (List.mem_cons_of_mem _ g)

theorem origin (h : Marked Short.answer μ) : initPage.desk.TrueFor μ := by
  have u := sized h
  refine ⟨?_,from_notes u initNotes (init_windows h)⟩
  intro k
  change (if k < 81 then initPage.entries k else freeZone).raise.Inside _
  split
  next b =>
    rw [init_entries k b]
    refine ⟨?_,init_bound u k b,?_⟩
    · change ((0:ℤ):ℝ) ≤ _
      rw [Int.cast_zero]
      exact mul_nonneg rpos.le (norm_nonneg _)
    change 0 ≤ (initRays k).1.raise.det ((col k).view μ) ∧
      (initRays k).2.raise.det ((col k).view μ) ≤ 0
    by_cases v : k = 9
    · subst k
      exact rays9 h
    by_cases w : k = 15
    · subst k
      exact rays15 h
    simp [initRays,v,w,Vec.raise,Focus.Vec.det]
  exact u.free k

#check @origin
#print axioms init_windows
#print axioms origin
end Ruler170.Focus.Lite
