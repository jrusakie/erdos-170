module

public import Ruler170.FocusInvoice
public import Ruler170.FocusRaisedTrail
public import Ruler170.FocusFinish

/-! Una hoja aceptada por el lector da las cinco cotas para toda medida
marcada que alcance la página de entrada. -/

@[expose] public section
open Real MeasureTheory Measure Set
namespace Ruler170.Focus.Lite
open Localization.Drift Exact

def Invoice.raise (d : Invoice) : Receipt :=
  ⟨d.p,d.a,d.b,d.c,d.lo,d.hi,d.cut,d.sq,d.bottom,d.top,d.mid,d.last⟩

theorem Invoice.fit_eq (d : Invoice) : d.fit = d.raise.fit := by rfl

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {d : Final} {s : Desk}

theorem Final.five (h : Marked Short.answer μ) (k : s.TrueFor μ)
    (e : d.ready s = true) : Five μ := by
  simp only [ready,Bool.and_eq_true] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨b,xlo⟩,xhi⟩,xcut⟩,xsq⟩,xbottom⟩,xtop⟩,xmid⟩,xlast⟩ := e
  rw [Invoice.fit_eq] at b
  refine Receipt.finish ?_ h.feasible h.cut b
  have H := sized h
  exact ⟨Row.sound H k.1 k.2 xlo,
    Row.sound H k.1 k.2 xhi,
    Row.sound H k.1 k.2 xcut,
    Row.sound H k.1 k.2 xsq,
    Row.sound H k.1 k.2 xbottom,
    Row.sound H k.1 k.2 xtop,
    Row.sound H k.1 k.2 xmid,
    Row.sound H k.1 k.2 xlast⟩

theorem Move.sufficient {l : List Move} (h : Marked Short.answer μ) (u : s.TrueFor μ)
    (e : replay d.ready l s = true) : Five μ :=
  sound (sized h) (test := d.ready) (fun _ x y ↦ Final.five h x y) u e

end Ruler170.Focus.Lite
open Ruler170.Focus.Lite
#check @Move.sufficient
#print axioms Final.five
#print axioms Move.sufficient
