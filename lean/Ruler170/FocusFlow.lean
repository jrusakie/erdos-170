module

public import Ruler170.FocusLite

/-! Cambios de estado y lectura de paquetes con enteros. -/

@[expose] public section
namespace Ruler170.Focus.Lite

namespace Zone

def excludes (w : Zone) (v : Vec) (m : Int) : Bool :=
  let d := if 0 < m then w.h else w.l
  let k := (-m*R)/d+1
  decide (-m*R < k*w.l ∧ -m*R < k*w.h) && Vec.slope w.p w.q v.opp k

end Zone

inductive Slice where
  | left (p : Vec)
  | right (q : Vec)
  | both (p q : Vec)
  | void

namespace Slice

def result (w : Zone) : Slice → Zone
  | left p => { w with p := p }
  | right q => { w with q := q }
  | both p q => { w with p := p, q := q }
  | void => { w with l := 1, h := 0 }

def check (w : Zone) (v : Vec) (m : Int) : Slice → Bool
  | left p => ({w with q := p}).excludes v m
  | right q => ({w with p := q}).excludes v m
  | both p q => ({w with q := p}).excludes v m && ({w with p := q}).excludes v m
  | void => w.excludes v m

end Slice

def inner (t : Col) (m d : Int) := decide (d^2 ≤ R*(m+refund t (-R)))
def outer (t : Col) (m d : Int) := decide (0 ≤ d ∧ R*(-m-refund t R) ≤ d^2)

inductive News where
  | inner (k : Nat) (d : Int)
  | outer (k : Nat) (d : Int)
  | ray (k : Nat) (v : Vec) (s : Slice)
  | entry (w : Win) (d : Int)
  | void

namespace News

def target : News → Claim
  | inner k _ => .shade k R
  | outer k _ => .shade k (-R)
  | ray k v _ => .beam k v
  | entry w _ => .win w
  | void => .zero

def accept (A : Atlas) (m : Int) : News → Bool
  | inner k d => Lite.inner (atCol k) m d
  | outer k d => Lite.outer (atCol k) m d
  | ray k v s => s.check (A k) v m
  | entry _ d => decide (d ≤ m)
  | void => decide (0 < m)

def write (A : Atlas) (i : Nat) (w : Zone) : Atlas := fun k ↦ if k = i then w else A k

def zones (A : Atlas) : News → Atlas
  | inner k d => write A k {A k with l := d}
  | outer k d => write A k {A k with h := d}
  | ray k _ s => write A k (s.result (A k))
  | entry .. => A
  | void => write A 1 {A 1 with l := 1, h := 0}

def books (l : Ledger) : News → Ledger
  | entry w d => fun v ↦ if v = w then d else l v
  | _ => l

end News

def freeZone : Zone := ⟨0,2*R,⟨0,0⟩,⟨0,0⟩⟩

structure Desk where
  A : Atlas
  l : Ledger

structure Fact where
  w : Win
  value : Int

def books : List Fact → Ledger
  | [] => fun _ ↦ -2*R
  | a::t => fun w ↦ if w = a.w then a.value else books t w

namespace Packet

def point (x i : Nat) := ((x >>> (48*i)) % 2^48 : Nat)

def zone (u : Nat) : Zone :=
  ⟨point u 0,point u 1,⟨(point u 2 : Int)-R,(point u 3 : Int)-R⟩,
    ⟨(point u 4 : Int)-R,(point u 5 : Int)-R⟩⟩

end Packet

/-- Las 80 zonas van en un solo entero, con 288 bits cada una. -/
structure Page where
  code : Nat
  notes : List Fact

def Page.entries (p : Page) (i : Nat) : Zone :=
  if i = 0 then freeZone else Packet.zone (p.code >>> (288*(i-1)))

def Page.desk (p : Page) : Desk :=
  ⟨fun i ↦ if i < 81 then p.entries i else freeZone, books p.notes⟩

def same (p q : Zone) := decide (p.l = q.l ∧ p.h = q.h ∧ p.p = q.p ∧ p.q = q.q)

def Page.matches (p : Page) (s : Desk) :=
  (List.range 81).all (fun i ↦ same (s.A i) (p.entries i)) &&
    p.notes.all (fun a ↦ decide (a.value ≤ s.l a.w))

namespace Packet

def field (u i : Nat) : Nat := (u >>> (64*i)) % (2^64)
def signed (u i : Nat) : Int := (field u i : Int) - 2^63

def mode (u : Nat) : Mode :=
  ⟨field u 0,⟨signed u 1,signed u 2⟩,signed u 3,
    if field u 4 == 0 then none else some (signed u 4)⟩

def modes : Nat → Nat → List Mode
  | 0,_ => []
  | n+1,u => mode u :: modes n (u >>> 320)

def win (w : Nat) : Win :=
  if w < 4096 then .low w else if w < 8192 then .tail (w-4096)
  else .up ((w-8192) >>> 12) (w % 4096)

def items : Nat → Nat → List Item
  | 0,_ => []
  | n+1,u =>
    let k := field u 0
    if k < 4096 then
      .ends k (field u 1) (field u 2) (field u 3) :: items n (u >>> 256)
    else if k < 8192 then
      .cone (k == 4097) (field u 1) (field u 2) (field u 3) (field u 4) (field u 5)
        (field u 6) (field u 7) :: items n (u >>> 512)
    else .use (win (k-8192)) (field u 1) :: items n (u >>> 128)

/-- Una fila empaquetada: los modos en `x` y los sumandos en `y`. -/
structure Sheet where
  x : Nat
  y : Nat
  l : Int
  r : Int
  a : Nat
  b : Nat

def Sheet.unpack (s : Sheet) : Row :=
  ⟨modes (field s.x 0) (s.x >>> 64),items (field s.y 0) (s.y >>> 64),s.l,s.r,s.a,s.b⟩

def row (x y : Nat) (l r : Int) (a b : Nat) : Sheet := ⟨x,y,l,r,a,b⟩
def page (u : Nat) (L : List Fact) : Page := ⟨u,L⟩

end Packet

structure Move where
  act : News
  row : Packet.Sheet

namespace Move

def ok (m : Move) (s : Desk) :=
  m.act.accept s.A (m.row.unpack.bid s.A s.l) && m.row.unpack.test s.A s.l m.act.target

def apply (m : Move) (s : Desk) : Desk := ⟨m.act.zones s.A,m.act.books s.l⟩

def replay (endTest : Desk → Bool) : List Move → Desk → Bool
  | [],s => endTest s
  | m::t,s => m.ok s && replay endTest t (m.apply s)

def link (a b : Page) (l : List Move) := replay b.matches l a.desk

def voidAt (k : Nat) (s : Desk) := decide ((s.A k).h < (s.A k).l)

end Move

end Ruler170.Focus.Lite
