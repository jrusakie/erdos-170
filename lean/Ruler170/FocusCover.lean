module

public import Ruler170.FocusBranch
public import Ruler170.FocusQuickSound
public import Ruler170.FocusOrigin
public import Ruler170.FocusInvoiceFive

/-! Recubrimiento finito para la localización. Cada corte usa una disyunción
cerrada que incluye la transformada nula. Ninguna caja hija se supone válida. -/

@[expose] public section
open Real MeasureTheory Measure Set
namespace Ruler170.Focus.Lite

open Ruler170.Harmonic Ruler170.Harmonic.Laplace Ruler170.Harmonic.Laplace.Extra
open Ruler170.Branches.Trees.Turn Localization.Drift Exact SparseRulers


variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a b s : Page}

omit [IsFiniteMeasure μ] in
theorem split_desk {t : Desk} (u : t.TrueFor μ) (k : ℕ) (p : Vec) :
    (t.half k p true).TrueFor μ ∨ (t.half k p false).TrueFor μ := by
  rcases le_total (p.raise.det ((col k).view μ)) 0 with l|r
  · left
    refine ⟨?_,u.2⟩
    intro i
    by_cases v : i = k
    · subst i
      have h := u.1 k
      simp only [Desk.half,upA,News.write,ite_true]
      exact ⟨h.1,h.2.1,h.2.2.1,l⟩
    simpa only [Desk.half,upA,News.write,ite_eq_right v] using u.1 i
  · right
    refine ⟨?_,u.2⟩
    intro i
    by_cases v : i = k
    · subst i
      have h := u.1 k
      simp only [Desk.half,upA,News.write,ite_true]
      exact ⟨h.1,h.2.1,r,h.2.2.2⟩
    simpa only [Desk.half,upA,News.write,ite_eq_right v] using u.1 i

theorem cover (h : Sized μ) (u : s.desk.TrueFor μ) {i : ℕ} {p : Vec}
    (j : divided s a b i p = true) : a.desk.TrueFor μ ∨ b.desk.TrueFor μ := by
  rw [divided,Bool.and_eq_true] at j
  exact (split_desk u i p).imp (fun t ↦ Page.keep h t j.1) (fun t ↦ Page.keep h t j.2)

omit [IsFiniteMeasure μ] in
theorem no_bad {t : Desk} (u : t.TrueFor μ) {w : Win} (e : t.bad w = true) : False := by
  have y := u.2 w.raise
  rw [upL,drop_raise] at y
  have r : 0 < t.l w ∧ Focus.Win.value μ w.raise ≤ 0 := by
    cases w <;> simp only [Desk.bad,decide_eq_true_eq,Bool.false_eq_true] at e
    · exact ⟨e,neg_nonpos.mpr measureReal_nonneg⟩
    · exact ⟨e,neg_nonpos.mpr measureReal_nonneg⟩
  exact (show (0:ℝ) < t.l w by exact_mod_cast r.1).not_ge
      (y.trans (mul_nonpos_of_nonneg_of_nonpos cpos.le r.2))

theorem Journey.trueFor (h : Sized μ) (e : Journey a b) (u : a.desk.TrueFor μ) :
    b.desk.TrueFor μ := by
  induction e with
  | block ok => exact Move.passage h u (Quick.link_spec ok)
  | trans _ _ f g => exact g (f u)

theorem Closed.five (h : Marked Short.answer μ) (e : Closed s) (u : s.desk.TrueFor μ) :
    Five μ := by
  have v := sized h
  induction e with
  | bill ok => exact Final.five h u ok
  | @clash s k ok => exact (Move.impossible (l := []) (k:=k) v u ok).elim
  | sign ok => exact (no_bad u ok).elim
  | fork ok _ _ f g => exact (cover v u ok).elim f g
  | back t _ f => exact f (t.trueFor v u)

theorem to_five (p : Closed initPage) : AtFive Short.answer :=
  fun _ _ h ↦ p.five h (origin h)

#check @to_five
#print axioms cover
#print axioms to_five
end Ruler170.Focus.Lite
