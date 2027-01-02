module

public import Ruler170.FocusCover

/-! Localización en la masa de referencia sin pedir átomos en 0,01 ni en 1/2.
Se usan los mismos sectores, ventanas y facturas del certificado de Focus. -/

@[expose] public section
open Real MeasureTheory Measure Set
namespace Ruler170.Focus
open Ruler170.Harmonic Ruler170.Harmonic.Laplace SparseRulers
open Ruler170.Branches.Trees.Turn Ruler170.Branches.Trees.Even
open Ruler170.Localization.Drift Ruler170.Exact Ruler170.Stationary Laplace.Extra
open Ruler170.Branches

structure Placed (μ : Measure ℝ) [IsFiniteMeasure μ] : Prop where
  feasible : Feasible μ
  mass : μ.real (Icc 0 1) = Short.answer
  cut : (μ.real (Icc 0 1))^2 ≤ 2.43677664
  left : LeftMass μ

theorem Placed.sized {μ : Measure ℝ} [IsFiniteMeasure μ] (h : Placed μ) :
    Sized μ := by
  have E := Enclose.verified_residuals.narrow.toTables.arc.enclosure
  have x := abs_lt.mp E.2.2.1
  have y := abs_lt.mp E.2.2.2
  have f := total h.feasible
  rw [h.mass,Enclose.verified_residuals.answer_eq] at f
  refine ⟨h.feasible,?_,?_⟩
  · rw [recenter (mem_ae_iff.mpr h.feasible.1),h.mass,Enclose.verified_residuals.answer_eq]
    unfold Stationary.printed at x
    norm_num [R,C,principal]
    constructor <;> linarith only [x.1,x.2]
  · unfold Stationary.printedSq at y
    norm_num [R,C,remainder]
    constructor <;> linarith only [y.1,y.2,f]

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem Placed.rays9 (h : Placed μ) :
    0 ≤ p9.det ((col 9).view μ) ∧ q9.det ((col 9).view μ) ≤ 0 := by
  have d : (col 9).p = 910643272211804580 := by decide +kernel
  apply inside_arc (k:=18) (a:=2200) (b:=3000) h.feasible (first18 h.feasible h.cut h.left).1
  · norm_num [Col.rate,d,D,angle,freq]
  all_goals decide +kernel

theorem Placed.rays15 (h : Placed μ) :
    0 ≤ p15.det ((col 15).view μ) ∧ q15.det ((col 15).view μ) ≤ 0 := by
  have d : (col 15).p = 1517738787019674300 := by decide +kernel
  apply inside_arc (k:=30) (a:=2023) (b:=3523) h.feasible (hull30 h.feasible h.cut h.left)
  · norm_num [Col.rate,d,D,angle,freq]
  all_goals decide +kernel


namespace Lite

theorem start_windows (h : Placed μ) (f : Fact) (g : f ∈ initNotes) :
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

theorem placed_origin (h : Placed μ) : initPage.desk.TrueFor μ := by
  have u := h.sized
  refine ⟨?_,from_notes u initNotes (start_windows h)⟩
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
      exact h.rays9
    by_cases w : k = 15
    · subst k
      exact h.rays15
    simp [initRays,v,w,Vec.raise,Focus.Vec.det]
  exact u.free k

variable {d : Final} {s : Desk}

theorem Final.five_placed (h : Placed μ) (k : s.TrueFor μ)
    (e : d.ready s = true) : Five μ := by
  simp only [ready,Bool.and_eq_true] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨b,xlo⟩,xhi⟩,xcut⟩,xsq⟩,xbottom⟩,xtop⟩,xmid⟩,xlast⟩ := e
  rw [Invoice.fit_eq] at b
  refine Receipt.finish ?_ h.feasible h.cut b
  have H := h.sized
  exact ⟨Row.sound H k.1 k.2 xlo,
    Row.sound H k.1 k.2 xhi,
    Row.sound H k.1 k.2 xcut,
    Row.sound H k.1 k.2 xsq,
    Row.sound H k.1 k.2 xbottom,
    Row.sound H k.1 k.2 xtop,
    Row.sound H k.1 k.2 xmid,
    Row.sound H k.1 k.2 xlast⟩

theorem Closed.five_placed {s : Page} (h : Placed μ) (e : Closed s) (u : s.desk.TrueFor μ) :
    Five μ := by
  have v := h.sized
  induction e with
  | bill ok => exact Final.five_placed h u ok
  | @clash s k ok => exact (Move.impossible (l := []) (k:=k) v u ok).elim
  | sign ok => exact (no_bad u ok).elim
  | fork ok _ _ f g => exact (cover v u ok).elim f g
  | back t _ f => exact f (t.trueFor v u)

theorem Closed.locate (e : Closed initPage) (h : Placed μ) : Five μ :=
  e.five_placed h (placed_origin h)

#check @Closed.locate
#print axioms placed_origin
#print axioms Closed.locate

end Lite
end Ruler170.Focus
