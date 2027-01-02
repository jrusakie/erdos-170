module

public import Ruler170.FocusPlain

/-! Datos de las contracciones sin dependencias de análisis. El transporte
a las filas de FocusBalance se demuestra aparte en Lean. -/

@[expose] public section
namespace Ruler170.Focus.Lite

def C : Nat := 10^14

structure Vec where
  x : Int
  y : Int
  deriving DecidableEq

namespace Vec

def opp (a : Vec) : Vec := ⟨-a.x,-a.y⟩
def dot (a b : Vec) := a.x*b.x+a.y*b.y
def cross (a b : Vec) := a.x*b.y-a.y*b.x
def sq (a : Vec) := a.dot a

def side (p v : Vec) (k : Int) := decide
  (0 < p.sq ∧ 0 ≤ p.cross v ∧ (p.dot v)^2 ≤ k^2*p.sq)

def rays (p q v : Vec) (k : Int) := decide
  (0 < p.cross q ∧ 0 ≤ p.dot v ∧ 0 ≤ q.dot v ∧
    k^2*p.sq ≤ (p.dot v)^2 ∧ k^2*q.sq ≤ (q.dot v)^2)

def slope (p q v : Vec) (k : Int) :=
  (decide (k ≤ 0) && (decide (v.sq ≤ k^2) || p.side v k || q.opp.side v k)) ||
  (decide (0 ≤ k) && rays p q v k)

end Vec

def R : Int := C

def endpoint (c k t : Int) := t*(k*R+c*t)/R^2

def radial (c k l h : Int) :=
  if c ≤ 0 then min (endpoint c k l) (endpoint c k h)
  else if 0 ≤ k*R+2*c*l then endpoint c k l
  else if k*R+2*c*h ≤ 0 then endpoint c k h
  else -(k^2)/(4*c)

def disk (v : Vec) (c : Int) := -v.sq/(4*c)

structure Zone where
  l : Int
  h : Int
  p : Vec
  q : Vec
  deriving DecidableEq

abbrev Atlas := Nat → Zone

/-- El seno del nodo 1001, leído con un desplazamiento en vez de una división. -/
def rim (t : Col) : Int := ((t.y >>> 160160 % radix : Nat):Int)-S

theorem rim_eq (t : Col) : rim t = t.sine 1001 := by
  have e : radix^1001 = 2^160160 := (Nat.pow_mul 2 160 1001).symm
  rw [rim,Col.sine,atNode,Nat.shiftRight_eq_div_pow,e]

def refund (t : Col) (c : Int) : Int :=
  ((-2*c*rim t - 48000*(c.natAbs:Int))*(D:Int))/((t.p:Int)*S)

structure Mode where
  k : Nat
  v : Vec
  c : Int
  witness : Option Int

namespace Mode

def ok (A : Atlas) (m : Mode) : Bool :=
  match m.witness with
  | none => decide (0 < m.c)
  | some d => Vec.slope (A m.k).p (A m.k).q m.v d

def price (A : Atlas) (m : Mode) : Int :=
  (match m.witness with
  | none => disk m.v m.c
  | some d => radial m.c d (A m.k).l (A m.k).h) + refund (atCol m.k) m.c

def left (m : Mode) := (atCol m.k).front (-m.v.x) (-m.v.y)
def right (m : Mode) := (atCol m.k).back (-m.c)
def credit (A : Atlas) (L : List Mode) := (L.map (price A)).sum

end Mode

abbrev Steps := Nat → Word

namespace Steps

def prefixCode (k : Nat) (a : Int) : Steps :=
  fun i ↦ .scale a (.below ((k+3-i)/4))

def join (z w : Steps) : Steps := fun i ↦ (z i).add (w i)

def interval (l r : Nat) (a : Int) : Steps :=
  join (prefixCode r a) (prefixCode l (-a))

def fixed (x : Int) : Steps := fun _ ↦ .const x

def total {α : Type} (f : α → Steps) (L : List α) : Steps :=
  fun i ↦ Word.collect (fun x ↦ f x i) L

def charged (w : Steps) (l : Int) : Steps :=
  fun i ↦ .scale S ((w i).sub (.const l))

end Steps

open Steps

def gate (k x y : Nat) : Steps :=
  (prefixCode k (-(x:Int))).join (interval (4000-k) 4000 (-(y:Int)))

def wedge (rev : Bool) (k i j x y : Nat) : Steps :=
  if rev then
    (interval (4000-k) 4000 (-(x:Int))).join (interval (4000-j) (4000-i) y)
  else
    (prefixCode k (-(x:Int))).join (interval i j y)

structure Pair where
  left : Steps
  right : Steps

namespace Pair

def one (w : Steps) : Pair := ⟨w,fixed 0⟩
def two (w : Steps) : Pair := ⟨fixed 0,w⟩
def both (p q : Pair) : Pair := ⟨p.left.join q.left,p.right.join q.right⟩
def zero : Pair := one (fixed 0)
def collect {α : Type} (f : α → Pair) (L : List α) :=
  L.foldr (fun a z ↦ (f a).both z) zero

end Pair

inductive Win where
  | low (i : Nat)
  | up (i j : Nat)
  | tail (i : Nat)
  deriving DecidableEq

namespace Win

def valid : Win → Bool
  | low _ => true
  | up i j => decide (i ≤ j)
  | tail i => decide (i ≤ 4000)

def code : Win → Int → Pair
  | low i,z => .one (prefixCode i z)
  | up i j,z => .one (interval i j (-z))
  | tail i,z => .two (interval i 4000 (-z))

end Win

abbrev Ledger := Win → Int

inductive Item where
  | use (w : Win) (x : Nat)
  | ends (k x y d : Nat)
  | cone (b : Bool) (k i j x y s B : Nat)

namespace Item

def code : Item → Pair
  | use w x => w.code (-(x:Int))
  | ends k x y _ => .one (gate k x y)
  | cone b k i j x y _ _ => .one (wedge b k i j x y)

def price (l : Ledger) : Item → Int
  | use w x => l w * (x:Int)
  | ends _ _ _ d => (C:Int)*d
  | cone .. => 0

def check (l : Ledger) : Item → Bool
  | use w _ => w.valid
  | ends k x y d => decide (0 < k ∧ k ≤ 4000 ∧ 1000*d^2 ≤ x*y*k)
  | cone _ k i j x y s B =>
    decide (0 < k ∧ i < j ∧ k+j ≤ 4000 ∧ s+k+j ≤ 4000 ∧ -(B:Int) ≤ l (.tail s) ∧
      0 < x ∧ y*(C*(k+j-i)+2000*B) ≤ x*C*k)

def credit (l : Ledger) (L : List Item) := (L.map (price l)).sum

end Item

def combine (p q : Quad) : Quad :=
  ⟨p.a.add q.a,p.b.add q.b,p.c.add q.c,p.d.add q.d⟩

def assess (q : Quad) (n : Nat) (w : Steps) (l : Int) : Bool :=
  let z := w.charged l
  checkAt n q 0 (z 0) && checkAt n q 1 (z 1) &&
    checkAt n q 2 (z 2) && checkAt n q 3 (z 3)

def patchWord (f : Nat → Int) : Nat → Word
  | 0 => .const 0
  | n+1 => (patchWord f n).add (.scale (f n) ((Word.below (n+1)).sub (.below n)))

def anchor (p : Int) (j : Nat) := 10000*(j:Int)-p

def moment (p : Int) : Quad :=
  let X := anchor p
  let B (j : Nat) := -6*(S:Int)*X j^2
  let T (j : Nat) := -12*(S:Int)*X j*X (j+1)
  ⟨patchWord B 50,patchWord (fun i ↦ B i+T i) 50,
    patchWord (fun i ↦ B (i+1)+T i) 50,patchWord (fun i ↦ B (i+1)) 50⟩

def assessMoment (t : Tile) (p : Int) (n : Nat) (w : Steps) (l : Int) :=
  (t.samples.sub (.const t.cost)).good && assess (combine (curve (t.samples.sub (.const t.cost))) (moment p)) n w l

inductive Claim where
  | beam (k : Nat) (v : Vec)
  | shade (k : Nat) (y : Int)
  | win (w : Win)
  | stairs (i j : Nat) (a b : Int)
  | spread (p : Int)
  | zero

namespace Claim

def left : Claim → Tile
  | beam k v => (atCol k).front v.x v.y
  | _ => .zero

def right : Claim → Tile
  | shade k y => (atCol k).back y
  | _ => .zero

def gates : Claim → Pair
  | win w => w.code R
  | stairs i j a b => .one ((Steps.prefixCode i a).join (Steps.prefixCode j b))
  | _ => .zero

def valid : Claim → Bool
  | win w => w.valid
  | _ => true

def mainCheck (t : Tile) (n : Nat) (w : Steps) (l : Int) : Claim → Bool
  | spread p => assessMoment t p n w l
  | _ => t.paid n (w.charged l)

end Claim

def principal : Int := 156101782110329
def remainder : Int := 43677663780209

def select (z l : Int) := if 0 ≤ l then z*l else (z+1)*l

structure Row where
  modes : List Mode
  items : List Item
  l : Int
  r : Int
  first : Nat
  other : Nat

namespace Row

def test (A : Atlas) (s : Ledger) (o : Claim) (f : Row) : Bool :=
  let a := (Tile.collect Mode.left f.modes).add o.left
  let b := (Tile.collect Mode.right f.modes).add o.right
  let w := (Pair.collect Item.code f.items).both o.gates
  o.valid && f.modes.all (Mode.ok A) && f.items.all (Item.check s) &&
    o.mainCheck a f.first w.left f.l && b.paid f.other (w.right.charged f.r)

def bid (A : Atlas) (s : Ledger) (f : Row) : Int :=
  Mode.credit A f.modes + (select principal f.l + select remainder f.r + Item.credit s f.items) / R

end Row
end Ruler170.Focus.Lite
