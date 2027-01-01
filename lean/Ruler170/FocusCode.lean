module

/-! Enteros de los residuos de localización. Cada cifra representa un nodo.
Las tablas se verifican aparte de las combinaciones que usan sus cifras. -/

@[expose] public section
namespace Ruler170.Focus

def radix : Nat := 2^160
def spread (m : Nat) : Nat := (radix^m-1)/(radix-1)
def viewMask : Nat := (2^159-1) * spread 1003

structure Word where
  val : Int
  lim : Int

namespace Word

def accept (w : Word) : Bool :=
  decide (w.lim < 2^159) && decide (0 ≤ w.val) &&
    (w.val.toNat &&& viewMask == w.val.toNat)

def const (a : Int) : Word := ⟨a * (spread 1003:Int), a.natAbs⟩
def below (k : Nat) : Word := ⟨spread (min 1003 k), 1⟩
def add (u v : Word) : Word := ⟨u.val+v.val, u.lim+v.lim⟩
def sub (u v : Word) : Word := ⟨u.val-v.val, u.lim+v.lim⟩
def scale (a : Int) (u : Word) : Word := ⟨a*u.val, (a.natAbs:Int) * u.lim⟩
def collect {α : Type} (f : α → Word) (xs : List α) : Word :=
  xs.foldr (fun a z ↦ (f a).add z) (const 0)

def next (w : Word) : Word := ⟨(w.val+2^159)/(radix:Int),w.lim⟩
def good (w : Word) := decide (w.lim < 2^159)
def inside (w : Word) (n : Nat) :=
  (w.add ((Word.const w.lim).sub (.scale w.lim (.below n)))).accept

end Word

def cells (w : Word) := w.inside 1000

structure Quad where
  a : Word
  b : Word
  c : Word
  d : Word

namespace Quad

def flat (q : Quad) := cells q.a && cells q.b && cells q.c && cells q.d

def flip (q : Quad) : Quad := ⟨q.d,q.c,q.b,q.a⟩

/-- Cambio (u,v) ↦ (2u+v,v) en las cuatro columnas. -/
def half (q : Quad) : Quad :=
  ⟨.scale 8 q.a,
   .add (.scale 12 q.a) (.scale 4 q.b),
   .add (.add (.scale 6 q.a) (.scale 4 q.b)) (.scale 2 q.c),
   .add (.add q.a q.b) (.add q.c q.d)⟩

def check : Nat → Quad → Bool
  | 0,q => q.flat
  | n+1,q => q.flat || (check n q.half && check n q.flip.half)

def right (q : Quad) := q.flip.half.flip

def offset (q : Quad) (w : Word) : Quad :=
  ⟨q.a.add w,q.b.add (.scale 3 w),q.c.add (.scale 3 w),q.d.add w⟩

/-- El índice está en orden creciente de la variable espacial. -/
def quarter (q : Quad) (r : Nat) :=
  if r < 2 then (if r = 0 then q.half.half else q.half.right)
  else (if r = 2 then q.right.half else q.right.right)

end Quad

/-- Las muestras son las de los nodos −1,0,…,1001 en milésimas. -/
def curve (w : Word) : Quad :=
  let p := w.next
  let q := p.next
  let s := (w.add q).sub (.scale 2 p)
  let t := (p.add q.next).sub (.scale 2 q)
  ⟨.scale 6 p,
   ((p.scale 12).add (.scale 6 q)).sub ((s.scale 2).add t),
   ((p.scale 6).add (.scale 12 q)).sub (s.add (.scale 2 t)),
   .scale 6 q⟩

def checkAt (n : Nat) (q : Quad) (r : Nat) (w : Word) :=
  Quad.check n ((q.quarter r).offset (.scale 384 w))

def inspect (n : Nat) (x : Word) (w : Nat → Word) : Bool :=
  let q := curve x
  x.good && checkAt n q 0 (w 0) && checkAt n q 1 (w 1) &&
    checkAt n q 2 (w 2) && checkAt n q 3 (w 3)

end Ruler170.Focus
