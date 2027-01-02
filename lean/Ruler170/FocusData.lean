module

public import Ruler170.FocusCode

/-! Datos numéricos de los tonos. Una sola tabla del exponencial sin centrar
sirve para la medida, el plegado y el término de Lebesgue. -/

@[expose] public section
namespace Ruler170.Focus

def S : Nat := 10^18
def D : Nat := 10*2^52
def pad : Nat := S * spread 1003
def raw (n : Nat) : Word := ⟨(n:Int)-pad,2*(S:Int)⟩
def atNode (n j : Nat) : Int := ((n / radix^j % radix : Nat):Int)-S

structure Col where
  p : Nat
  x : Nat
  y : Nat

namespace Col

def sine (t : Col) (j : Nat) := atNode t.y j
def cosine (t : Col) (j : Nat) := atNode t.x j

def validDigits (x : Nat) : Bool := x &&& ((2^61-1)*spread 1003) == x

def close (w : Word) : Bool :=
  let e := Word.const (4*(S:Int))
  (e.sub w).inside 1002 && (e.add w).inside 1002

def recurrent (t : Col) (a b : Int) : Bool :=
  let x := raw t.x
  let y := raw t.y
  decide (t.cosine 0 = a) && decide (t.sine 0 = -b) &&
    close ((x.next.scale S).sub ((x.scale a).sub (y.scale b))) &&
    close ((y.next.scale S).sub ((x.scale b).add (y.scale a)))

def fit (t : Col) (a b : Int) : Bool :=
  decide (0 < t.p) && decide (t.p ≤ 1000*D) && validDigits t.x &&
    validDigits t.y && t.recurrent a b

def tax (t : Col) : Int := (((3*10^6*t.p^4)/(128*D^4) : Nat):Int) + 30001

end Col

structure Tile where
  samples : Word
  cost : Int

namespace Tile

def atom (x : Nat) (a e : Int) : Tile := ⟨(raw x).scale a, (a.natAbs:Int)*e⟩
def add (a b : Tile) : Tile := ⟨a.samples.add b.samples, a.cost+b.cost⟩
def zero : Tile := ⟨.const 0,0⟩
def collect {α : Type} (f : α → Tile) (xs : List α) : Tile :=
  xs.foldr (fun a z ↦ (f a).add z) zero

def paid (w : Tile) (n : Nat) (z : Nat → Word) :=
  inspect n (w.samples.sub (.const w.cost)) z

end Tile

def Col.front (t : Col) (a b : Int) : Tile :=
  (Tile.atom t.x a t.tax).add (Tile.atom t.y b t.tax)

def Col.back (t : Col) (c : Int) : Tile := Tile.atom t.x c t.tax

end Ruler170.Focus
