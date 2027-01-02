module

public import Ruler170.FocusBegin
public import Ruler170.FocusInvoice
public import Ruler170.FocusQuick

/-! Sustitución de una cara angular por el rayo común de dos hijos.
El signo del determinante decide en qué dirección se continúa. -/

@[expose] public section
namespace Ruler170.Focus.Lite

def Desk.half (s : Desk) (i : Nat) (p : Vec) (first : Bool) : Desk :=
  ⟨News.write s.A i (if first then {s.A i with q := p} else {s.A i with p := p}),s.l⟩

def divided (s a b : Page) (i : Nat) (p : Vec) :=
  a.matches (s.desk.half i p true) && b.matches (s.desk.half i p false)

def Desk.bad (w : Win) (s : Desk) : Bool :=
  match w with
  | .low _ => false
  | _ => decide (0 < s.l w)

/-- Una trayectoria finita. Los objetos que certifican los enlaces pueden
quedar ocultos dentro de los teoremas de cada paquete. -/
inductive Journey : Page → Page → Prop
  | block {a b : Page} {l : List Move} (ok : Quick.link a b l = true) : Journey a b
  | trans {a b c : Page} (x : Journey a b) (y : Journey b c) : Journey a c

inductive Closed : Page → Prop
  | bill {s : Page} {d : Final} (ok : d.ready s.desk = true) : Closed s
  | clash {s : Page} {k : Nat} (ok : Move.voidAt k s.desk = true) : Closed s
  | sign {s : Page} {w : Win} (ok : s.desk.bad w = true) : Closed s
  | fork {s a b : Page} {i : Nat} {p : Vec} (ok : divided s a b i p = true)
      (x : Closed a) (y : Closed b) : Closed s
  | back {s t : Page} (e : Journey s t) (h : Closed t) : Closed s

end Ruler170.Focus.Lite
