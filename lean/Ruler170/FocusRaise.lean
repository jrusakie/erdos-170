module

public import Ruler170.FocusFlow
public import Ruler170.FocusIdent
public import Ruler170.FocusTrail

/-! Equivalencia de las dos lecturas de los modos y de los escalones.
El dato ligero nunca afirma nada sobre una medida por sí solo. -/

@[expose] public section
namespace Ruler170.Focus.Lite

def Vec.raise (v : Vec) : Focus.Vec := ⟨v.x,v.y⟩
def Zone.raise (z : Zone) : Focus.Zone := ⟨z.l,z.h,z.p.raise,z.q.raise⟩
def upA (A : Atlas) : Focus.Atlas := fun k ↦ (A k).raise
def Mode.raise (m : Mode) : Focus.Mode := ⟨m.k,m.v.raise,m.c,m.witness⟩
def Pair.raise (p : Pair) : Focus.Pair := ⟨p.left,p.right⟩

def Win.raise : Win → Focus.Win
  | low i => .low i
  | up i j => .up i j
  | tail i => .tail i

def dropWin : Focus.Win → Win
  | .low i => .low i
  | .up i j => .up i j
  | .tail i => .tail i

theorem drop_raise (w : Win) : dropWin w.raise = w := by cases w <;> rfl
theorem raise_drop (w : Focus.Win) : (dropWin w).raise = w := by cases w <;> rfl

def upL (l : Ledger) : Focus.Ledger := fun w ↦ l (dropWin w)

def Item.raise : Item → Focus.Item
  | use w x => .use w.raise x
  | ends k x y d => .ends k x y d
  | cone b k i j x y s B => .cone b k i j x y s B

theorem refund_eq (t : Col) (c : ℤ) : refund t c = t.refund c := by
  simp only [refund,rim_eq,Col.refund,Int.natCast_natAbs]

theorem Mode.ok_eq (A : Atlas) (m : Mode) : m.ok A = m.raise.ok (upA A) := by
  obtain ⟨k,v,c,_|w⟩ := m <;> rfl

theorem Mode.price_eq (A : Atlas) (m : Mode) : m.price A = m.raise.price (upA A) := by
  obtain ⟨k,v,c,_|w⟩ := m <;>
    simp only [price,atCol_eq,refund_eq,raise,Focus.Mode.price] <;> rfl

theorem Mode.left_eq (m : Mode) : m.left = m.raise.left := by
  rw [left,atCol_eq]
  rfl

theorem Mode.right_eq (m : Mode) : m.right = m.raise.right := by
  rw [right,atCol_eq]
  rfl

theorem Win.valid_eq (w : Win) : w.valid = w.raise.valid := by cases w <;> rfl

theorem Win.code_eq (w : Win) (x : ℤ) : (w.code x).raise = w.raise.code x := by
  cases w <;> rfl

theorem Item.ok_eq (l : Ledger) (i : Item) : i.check l = i.raise.check (upL l) := by
  cases i with
  | use w _ => exact w.valid_eq
  | _ => rfl

theorem Item.price_eq (l : Ledger) (i : Item) : i.price l = i.raise.price (upL l) := by
  cases i with
  | use w x =>
    simp only [price,raise,Focus.Item.price,upL,drop_raise]
  | _ => rfl

theorem Item.code_eq (i : Item) : i.code.raise = i.raise.code := by
  cases i with
  | use w x => exact w.code_eq _
  | _ => rfl

theorem Item.collection (L : List Item) :
    (Pair.collect code L).raise = Focus.Pair.collect Focus.Item.code (L.map raise) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    change a.code.raise.both (Pair.collect code t).raise =
      a.raise.code.both (Focus.Pair.collect Focus.Item.code (t.map raise))
    rw [code_eq,ih]

theorem Mode.collection {x : Mode → Tile} {y : Focus.Mode → Tile}
    (e : ∀ a, x a = y (raise a)) (L : List Mode) :
    Tile.collect x L = Tile.collect y (L.map raise) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    change (x a).add (Tile.collect x t) = (y (raise a)).add (Tile.collect y (t.map raise))
    rw [e,ih]

end Ruler170.Focus.Lite
open Ruler170.Focus.Lite
#print axioms Mode.price_eq
#print axioms Item.collection
