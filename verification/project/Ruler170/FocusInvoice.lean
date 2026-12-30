module

public import Ruler170.FocusFlow

/-! Las ocho filas de una hoja, con todos sus márgenes calculados sobre enteros. -/

@[expose] public section
namespace Ruler170.Focus.Lite

structure Invoice where
  p : Int
  a : Int
  b : Int
  c : Int
  lo : Int
  hi : Int
  cut : Int
  sq : Int
  bottom : Int
  top : Int
  mid : Int
  last : Int

namespace Invoice

def due (d : Invoice) : Int :=
  max (3750*((d.a-d.b)*d.hi-(d.mid+d.bottom)*R))
      (690*((d.a-d.c)*d.hi-(d.last+d.bottom)*R))

def fit (d : Invoice) := decide (
  0 ≤ d.a ∧ d.a ≤ d.b ∧ d.a ≤ d.c ∧
  62192267400000 ≤ d.lo ∧ -63028717000000 ≤ d.hi ∧
  0 ≤ 100000000*d.sq+1622*d.lo ∧
  1622*d.due ≤ 441600*R^2+100000000*d.cut*R ∧
  1622*d.due ≤ 63281246*R^2+100000000*(d.a*d.hi+d.top*R))

end Invoice

structure Final where
  p : Int
  a : Int
  b : Int
  c : Int
  lo : Row
  hi : Row
  cut : Row
  sq : Row
  bottom : Row
  top : Row
  mid : Row
  last : Row

namespace Final

def amounts (d : Final) (s : Desk) : Invoice :=
  ⟨d.p,d.a,d.b,d.c,
    d.lo.bid s.A s.l,
    d.hi.bid s.A s.l,
    d.cut.bid s.A s.l,
    d.sq.bid s.A s.l,
    d.bottom.bid s.A s.l,
    d.top.bid s.A s.l,
    d.mid.bid s.A s.l,
    d.last.bid s.A s.l⟩

def ready (d : Final) (s : Desk) :=
  (d.amounts s).fit &&
  d.lo.test s.A s.l (.win (.low 200)) &&
  d.hi.test s.A s.l (.win (.up 0 640)) &&
  d.cut.test s.A s.l (.win (.up 200 720)) &&
  d.sq.test s.A s.l (.spread d.p) &&
  d.bottom.test s.A s.l (.stairs 720 640 R (-d.a)) &&
  d.top.test s.A s.l (.stairs 720 640 (-R) d.a) &&
  d.mid.test s.A s.l (.stairs 800 640 (-R) d.b) &&
  d.last.test s.A s.l (.stairs 880 640 (-R) d.c)

end Final
end Ruler170.Focus.Lite
