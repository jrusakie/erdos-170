module

public import Ruler170.FocusRaisedRow

/-! Lectura de las modificaciones de una caja ligera en el modelo real.
Cada test utiliza el estado previo a la modificación. -/

@[expose] public section
open Real MeasureTheory Measure Set
namespace Ruler170.Focus.Lite

def Slice.raise : Slice → Focus.Slice
  | left p => .left p.raise
  | right q => .right q.raise
  | both p q => .both p.raise q.raise
  | void => .void

theorem Slice.check_eq (s : Slice) (w : Zone) (v : Vec) (m : ℤ) :
    s.check w v m = s.raise.check w.raise v.raise m := by
  cases s <;> rfl

theorem Slice.result_eq (s : Slice) (w : Zone) :
    (s.result w).raise = s.raise.result w.raise := by
  cases s <;> rfl

def News.raise : News → Focus.News
  | inner k d => .inner k d
  | outer k d => .outer k d
  | ray k v s => .ray k v.raise s.raise
  | entry w d => .entry w.raise d
  | void => .void

theorem News.target_eq (b : News) : b.target.raise = b.raise.target := by
  cases b <;> rfl

theorem News.accept_eq (b : News) (A : Atlas) (m : ℤ) :
    b.accept A m = b.raise.accept (upA A) m := by
  cases b with
  | inner k d =>
    simp only [accept,Lite.inner,refund_eq,atCol_eq,raise,Focus.News.accept,Col.inner]
    rfl
  | outer k d =>
    simp only [accept,Lite.outer,refund_eq,atCol_eq,raise,Focus.News.accept,Col.outer]
    rfl
  | ray k v s => exact s.check_eq (A k) v m
  | _ => rfl

theorem News.write_eq (A : Atlas) (i : ℕ) (z : Zone) :
    upA (write A i z) = Focus.News.write (upA A) i z.raise := by
  funext k
  simp only [write,Focus.News.write,upA]
  split <;> rfl

theorem News.zones_eq (b : News) (A : Atlas) :
    upA (b.zones A) = b.raise.zones (upA A) := by
  cases b <;> simp only [zones,raise,Focus.News.zones,write_eq,Slice.result_eq] <;> rfl

theorem News.books_eq (b : News) (l : Ledger) :
    upL (b.books l) = b.raise.books (upL l) := by
  cases b with
  | entry w d =>
    funext z
    have e : dropWin z = w ↔ z = w.raise := by
      constructor
      · intro p
        rw [← p,raise_drop]
      · intro p
        rw [p,drop_raise]
    simp only [books,upL,raise,Focus.News.books,e]
  | _ => rfl

def Desk.TrueFor (μ : Measure ℝ) (s : Desk) : Prop :=
  Valid μ (upA s.A) ∧ Holds μ (upL s.l)

theorem Move.advance {μ : Measure ℝ} [IsFiniteMeasure μ] {m : Move} {s : Desk}
    (h : Sized μ) (u : s.TrueFor μ) (e : m.ok s = true) :
    (m.apply s).TrueFor μ := by
  rw [ok,Bool.and_eq_true,News.accept_eq] at e
  have E := Row.sound h u.1 u.2 e.2
  rw [News.target_eq] at E
  change Valid μ (upA (m.act.zones s.A)) ∧ Holds μ (upL (m.act.books s.l))
  rw [News.zones_eq,News.books_eq]
  exact Focus.News.learn h.feasible u.1 u.2 E e.1

end Ruler170.Focus.Lite
open Ruler170.Focus.Lite
#check @Move.advance
#print axioms Move.advance
