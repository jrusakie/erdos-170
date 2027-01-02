module

public import Ruler170.FocusRaisedNews

/-! Lectura de una trayectoria entera con olvido de ventanas en el cambio
de página. Los datos no registrados sólo tienen la cota trivial de la masa. -/

@[expose] public section
open Real MeasureTheory Measure Set
namespace Ruler170.Focus.Lite

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {s : Desk} {p : Page}

theorem books_hold (h : Sized μ) {l : Ledger} (v : Holds μ (upL l)) {L : List Fact}
    (b : L.all (fun a ↦ decide (a.value ≤ l a.w)) = true) : Holds μ (upL (books L)) := by
  induction L with
  | nil => exact h.baseline
  | cons a t ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at b
    intro w
    simp only [books,upL]
    split
    next e =>
      have c : (a.value : ℝ) ≤ l (dropWin w) := by
        rw [e]
        exact_mod_cast b.1
      exact c.trans (v w)
    exact ih b.2 w

theorem Page.keep (h : Sized μ) (u : s.TrueFor μ) (k : p.matches s = true) :
    p.desk.TrueFor μ := by
  rw [Page.matches,Bool.and_eq_true,List.all_eq_true] at k
  refine ⟨?_,books_hold h u.2 k.2⟩
  intro i
  change (if i < 81 then p.entries i else freeZone).raise.Inside _
  split
  next b =>
    have e := k.1 i (List.mem_range.mpr b)
    rw [same,decide_eq_true_eq] at e
    have d : s.A i = p.entries i := by
      generalize s.A i = z at e ⊢
      generalize p.entries i = z' at e ⊢
      cases z
      cases z'
      simp only [Zone.mk.injEq]
      exact e
    rw [← d]
    exact u.1 i
  exact h.free i

namespace Move
variable {l : List Move} {a b : Page} {k : ℕ}

theorem sound (h : Sized μ) {test : Desk → Bool} {P : Prop}
    (f : ∀ t : Desk, t.TrueFor μ → test t = true → P) (u : s.TrueFor μ)
    (e : replay test l s = true) : P := by
  induction l generalizing s with
  | nil => exact f s u e
  | cons m t ih =>
    rw [replay,Bool.and_eq_true] at e
    exact ih (advance h u e.1) e.2

theorem passage (h : Sized μ) (u : a.desk.TrueFor μ) (e : link a b l = true) :
    b.desk.TrueFor μ :=
  sound h (test := b.matches) (fun _ x y ↦ Page.keep h x y) u (l := l) e

theorem impossible (h : Sized μ) (u : s.TrueFor μ) (e : replay (voidAt k) l s = true) :
    False := by
  apply sound h _ u e
  intro t w g
  rw [voidAt,decide_eq_true_eq] at g
  exact (show ((t.A k).h:ℝ) < (t.A k).l by exact_mod_cast g).not_ge
    ((w.1 k).1.trans (w.1 k).2.1)

end Move
end Ruler170.Focus.Lite
open Ruler170.Focus.Lite
#check @Move.passage
#print axioms Move.passage
#print axioms Move.impossible
