module

public import Ruler170.FocusDesk

/-! Aceptación secuencial de mejoras. La fila se prueba siempre con la
caja anterior. Cada bloque expone sus premisas y una nueva caja finita. -/

@[expose] public section
open Real MeasureTheory Measure Set
namespace Ruler170.Focus
open Ruler170.Harmonic Ruler170.Harmonic.Laplace SparseRulers

structure Move where
  act : News
  row : Row

namespace Move

def ok (m : Move) (s : Desk) :=
  m.act.accept s.A (m.row.bid s.A s.l) && m.row.test s.A s.l m.act.target

def apply (m : Move) (s : Desk) : Desk := ⟨m.act.zones s.A,m.act.books s.l⟩

def replay (endTest : Desk → Bool) : List Move → Desk → Bool
  | [],s => endTest s
  | m::t,s => m.ok s && replay endTest t (m.apply s)

def link (a b : Page) (l : List Move) := replay b.matches l a.desk

def voidAt (k : ℕ) (s : Desk) := decide ((s.A k).h < (s.A k).l)

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {m : Move} {s : Desk}
  {l : List Move} {a b : Page} {k : ℕ}

theorem advance (h : Sized μ) (u : s.TrueFor μ) (e : m.ok s = true) :
    (m.apply s).TrueFor μ := by
  rw [ok,Bool.and_eq_true] at e
  exact News.learn h.feasible u.1 u.2 (Row.sound h u.1 u.2 e.2) e.1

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
end Ruler170.Focus
open Ruler170.Focus
#check @Move.passage
#print axioms Move.passage
#print axioms Move.impossible
