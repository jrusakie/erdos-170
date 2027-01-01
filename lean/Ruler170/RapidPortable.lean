module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Rat.Cast.OfScientific
public import Mathlib.Data.Nat.Factorial.Basic

/-! Parte ejecutable del verificador racional de GOLD sin el grafo analítico.
Los polinomios se representan en el mismo formato de nudos que en Rapid.
Ruler170.RapidPortableProof coteja esta función con Rapid.Codec.evaluate. -/

@[expose] public section
namespace Ruler170.Portable

def add : List ℤ → List ℤ → List ℤ
  | [],p => p
  | a::p,[] => a::p
  | a::p,b::q => (a+b)::add p q

def mul (k : ℤ) (p : List ℤ) := p.map (fun x ↦ k*x)

def comb (c a b : ℤ) (p : List ℤ) :=
  add [c] (add (mul a p) (0::mul b p))

def qpoly (a b s : ℤ) :=
  let step (c : ℤ) := comb c a b
  step (1110*s^5) (step (928*s^4) (step (-352*s^3)
    (step (-149*s^2) (step (50*s) [9]))))

def translate (s : ℤ) : List ℤ → List ℤ
  | [] => []
  | c::t => comb c s 1 (translate s t)

def times : List ℤ → List ℤ → List ℤ
  | [],_ => []
  | a::p,q => add (mul a (0::q)) (times p (0::q))

abbrev Row := List ℤ

abbrev Knot := ℤ × Row

abbrev Sheet := List Knot

def encode : Row → ℕ → Row
  | [],_ => []
  | a::p,i => (i.factorial:ℤ)*a :: encode p (i+1)

def decode (n : ℕ) : Row → ℕ → Row
  | [],_ => []
  | a::p,i => ((n.factorial / i.factorial : ℕ):ℤ)*a :: decode n p (i+1)

def turn : Row → Row
  | [] => []
  | a::p => a::mul (-1) (turn p)

def liftKnot (u : Knot) : Knot := (u.1,encode (translate u.1 u.2) 0)

def lowerKnot (n : ℕ) (u : Knot) : Knot := (u.1,translate (-u.1) (decode n u.2 0))

def multiply (u v : Knot) : Knot := (u.1+v.1,times u.2 v.2)

def pairs (u v : Sheet) : Sheet := u.flatMap fun p ↦ v.map (multiply p)

def collect (a : Knot) : Sheet → Sheet
  | [] => [a]
  | b::u => if a.1 = b.1 then (a.1,add a.2 b.2)::u else b::collect a u

def unionAt (u : Sheet) := u.foldr collect []

def height : Sheet → ℕ
  | [] => 0
  | p::u => max p.2.length (height u)

structure Chart where
  den : ℕ
  pos : 0 < den
  list : Sheet

namespace Chart

def const (k : ℤ) (p : Row) : Chart := ⟨1,by decide,[(k,p)]⟩

def scaled (a : ℤ) (u : Sheet) : Sheet := u.map fun p ↦ (p.1,mul a p.2)

def scale (a : ℤ) (d : ℕ) (hd : 0 < d) (f : Chart) : Chart :=
  ⟨d*f.den,Nat.mul_pos hd f.pos,scaled a f.list⟩

def plus (f g : Chart) : Chart :=
  ⟨f.den*g.den,Nat.mul_pos f.pos g.pos,scaled g.den f.list ++ scaled f.den g.list⟩

def productAt (d : ℕ) (hd : 0 < d) (f g : Chart) : Chart :=
  let v := unionAt (pairs (unionAt (f.list.map liftKnot)) (unionAt (g.list.map liftKnot)))
  let n := height v
  ⟨d*n.factorial*(f.den*g.den),
    Nat.mul_pos (Nat.mul_pos hd (Nat.factorial_pos n)) (Nat.mul_pos f.pos g.pos),
    v.map (lowerKnot n)⟩

end Chart

def radius (h : ℤ) : Row → ℤ
  | [] => 0
  | c::p => |c| + h*radius h p

def fits (p : Row) (z : ℤ) : ℕ → ℤ → ℤ → Bool
  | 0,l,r => decide (radius (r-l) (translate l p) ≤ z)
  | n+1,l,r =>
    if radius (r-l) (translate l p) ≤ z then true else
      let m := (l+r)/2
      fits p z n l m && fits p z n m r

def active (k : ℤ) : Sheet → Row
  | [] => []
  | j::u => if j.1 ≤ k then add j.2 (active k u) else active k u

def after (k r : ℤ) : Sheet → ℤ
  | [] => r
  | j::u => if k < j.1 then min j.1 (after k r u) else after k r u

def inspect (n : ℕ) (u : Sheet) (l r z : ℤ) : Bool :=
  (l::u.map Prod.fst).all fun k ↦
    if l ≤ k ∧ k ≤ r then fits (active k u) z n k (after k r u) else true

def sampleRow (x : ℤ) : Row → ℤ
  | [] => 0
  | a::p => a + x*sampleRow x p

namespace Chart

def sample (f : Chart) (x : ℤ) : ℚ := (sampleRow x (active x f.list):ℚ)/f.den

def bounded (f : Chart) (n : ℕ) (l r : ℤ) (e : ℚ) : Bool :=
  inspect n f.list l r ⌊e*f.den⌋

def sub (f g : Chart) : Chart := f.plus (g.scale (-1) 1 (by decide))

def allAt (k : ℤ) : Sheet → Sheet
  | [] => []
  | j::u => (max k j.1,j.2)::allAt k u

def band (k l : ℤ) (f : Chart) : Chart :=
  ⟨f.den,f.pos,allAt k f.list ++ scaled (-1) (allAt l f.list)⟩

def invert (u : Sheet) : Sheet := u.map fun j ↦ (-j.1,mul (-1) (turn j.2))

def turned (k l : ℤ) (f : Chart) : Chart :=
  ⟨f.den,f.pos,invert (allAt k f.list) ++ scaled (-1) (invert (allAt l f.list))⟩

end Chart

structure Grid where
  d : ℕ
  hd : 0 < d
  s : ℤ

namespace Grid

variable (b : Grid)

def front : ℚ := (b.s:ℚ)/b.d

def whole (f : Chart) := f.band b.s b.d

def reverse (f : Chart) := f.turned b.s b.d

def pair (f g : Chart) := Chart.productAt b.d b.hd f g

def star (f g : Chart) := b.pair (b.whole f) (b.whole g)

def cross (f g : Chart) := b.pair (b.reverse f) (b.whole g)

end Grid

namespace Grid

def modelRow (b : Grid) : Chart :=
  ⟨1000*(2*b.d)^5,Nat.mul_pos (by decide) (Nat.pow_pos (Nat.mul_pos (by decide) b.hd)),[(0,qpoly (-3*b.d) 6 (2*b.d))]⟩

def highRow : Chart := ⟨10000,by decide,[(0,[15959])]⟩

def window (b : Grid) (g : Chart) (n : ℕ) (l r : ℤ) : Bool :=
  decide (b.front ≤ 0.1602 ∧ 10000*l = 1602*b.d ∧ 10000*r = 8398*b.d) &&
    g.bounded n b.s l 0.001 &&
    (g.sub b.modelRow).bounded n l r 0.001 &&
    (g.sub highRow).bounded n r b.d 0.001

end Grid

structure Offer where
  grid : Grid
  g : Chart
  q : Chart
  u : ℚ
  depth : ℕ

namespace Offer

def one : Chart := Chart.const 0 [1]

def weigh (u : ℚ) (g : Chart) := g.scale u.num u.den u.den_pos

variable (p : Offer)

def first := ((weigh p.u p.g).plus (p.grid.cross p.g p.g)).sub one

def second := ((weigh p.u p.q).plus
  ((p.grid.star p.q p.g).plus (p.grid.cross p.q p.g))).sub one

def dot (b : Grid) (q f : Chart) := (b.pair (b.reverse q) f).sample 0

def massQ := p.u + dot p.grid p.g one - dot p.grid p.q p.first

def fitsBox (e : ℚ) : Bool :=
  decide (0.160103 ≤ p.grid.front ∧ p.grid.front ≤ 0.160297 ∧
    |p.u-0.6266| ≤ 0.001 ∧ |p.g.sample p.grid.s| ≤ e) &&
  p.grid.window p.g p.depth (1602*p.grid.d/10000) (8398*p.grid.d/10000) &&
  p.g.bounded p.depth p.grid.s p.grid.d 2 &&
  p.q.bounded p.depth p.grid.s p.grid.d 1.4

def accept (e : ℚ) : Bool :=
  p.fitsBox e && decide (|1-dot p.grid p.q p.g| ≤ e) &&
  p.first.bounded p.depth p.grid.s p.grid.d e &&
  p.second.bounded p.depth p.grid.s p.grid.d e

end Offer

namespace Offer

def dyadic (n : ℕ) (u : ℚ) : ℚ :=
  (⌊(2:ℚ)^(n+2)*u⌋:ℚ) / 2^(n+2)

def certify (n : ℕ) (e : ℚ) (p : Offer) : Option ℚ :=
  if p.accept e then
    let m := p.massQ
    let y := dyadic n m
    if |y-m| + 46000000*e^2 < (1/2:ℚ)^n then some y else none
  else none

end Offer

def expand (d : ℕ) : ℕ → Row → Row
  | _,[] => []
  | n,a::p => a*(d:ℤ)^n :: expand d (n-1) p

def fromRows (d m den : ℕ) (rows : Sheet) : Chart :=
  ⟨max 1 (den*d^m),lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),
    rows.map fun p ↦ (p.1,expand d m p.2)⟩

def offer (d m den : ℕ) (s z : ℤ) (g q : Sheet) (depth : ℕ) : Offer :=
  let D := max 1 d
  ⟨⟨D,lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),s⟩,fromRows D m den g,fromRows D m den q,
    (z:ℚ)/den,depth⟩

def tolerance (n : ℕ) : ℚ := (1/2:ℚ)^((n+1)/2+14)

def verify (n : ℕ) (p : Offer) : Option ℚ := Offer.certify n (tolerance n) p

def amount : ℚ := (1561017821103299203438135867850355403581919311661632284821158875284776770483 : ℚ) / 10^75

namespace Codec

def rows : ℕ → List ℤ → Option (Sheet × List ℤ)
  | 0, l => some ([], l)
  | k+1, j::n::l => do
    if n < 0 ∨ l.length < n.toNat then none else
    let (u,r) ← rows k (l.drop n.toNat)
    return ((j,l.take n.toNat)::u,r)
  | _+1, _ => none

def readSheet : List ℤ → Option (Sheet × List ℤ)
  | n::l => if n < 0 then none else rows n.toNat l
  | [] => none

def read : List ℤ → Option Offer
  | d::m::den::s::z::depth::r => do
    if d ≤ 0 ∨ m < 0 ∨ den ≤ 0 ∨ depth < 0 then none else
    let (g,u) ← readSheet r
    let (q,v) ← readSheet u
    if v.isEmpty then some (offer d.toNat m.toNat den.toNat s z g q depth.toNat)
    else none
  | _ => none

def decode (s : String) : Option Offer := do
  let l ← (s.splitToList (· == ' ')).mapM String.toInt?
  read l

def evaluate (n : ℕ) (s : String) : Option ℚ :=
  if n ≤ 247 then some amount else (decode s).bind (verify n)

end Codec

end Ruler170.Portable
