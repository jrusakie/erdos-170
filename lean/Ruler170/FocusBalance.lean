module

public import Ruler170.FocusClaim

/-! Una desigualdad certificada para las dos medidas simultáneamente.
Los límites de la masa y del plegado son intervalos enteros de una unidad. -/

@[expose] public section
open Real MeasureTheory Measure Set
namespace Ruler170.Focus
open Ruler170.Harmonic Ruler170.Harmonic.Laplace SparseRulers

def principal : ℤ := 156101782110329
def remainder : ℤ := 43677663780209

structure Sized (μ : Measure ℝ) : Prop where
  feasible : Feasible μ
  main : μ.real univ * (R:ℝ) ∈ Icc (principal:ℝ) ((principal:ℝ)+1)
  side : (fold μ).real univ * (R:ℝ) ∈ Icc (remainder:ℝ) ((remainder:ℝ)+1)

def select (z l : ℤ) := if 0 ≤ l then z*l else (z+1)*l

structure Row where
  modes : List Mode
  items : List Item
  l : ℤ
  r : ℤ
  first : ℕ
  other : ℕ

namespace Row

def test (A : Atlas) (s : Ledger) (o : Claim) (f : Row) : Bool :=
  let a := (Tile.collect Mode.left f.modes).add o.left
  let b := (Tile.collect Mode.right f.modes).add o.right
  let w := (Pair.collect Item.code f.items).both o.gates
  o.valid && f.modes.all (Mode.ok A) && f.items.all (Item.check s) &&
    o.mainCheck a f.first w.left f.l && b.paid f.other (w.right.charged f.r)

def bid (A : Atlas) (s : Ledger) (f : Row) : ℤ :=
  Mode.credit A f.modes + (select principal f.l + select remainder f.r + Item.credit s f.items) / R

theorem select_le {a : ℝ} {z : ℤ} (h : a ∈ Icc (z:ℝ) ((z:ℝ)+1)) (l : ℤ) :
    (select z l:ℝ) ≤ a*l := by
  unfold select
  split
  next b =>
    rw [Int.cast_mul]
    exact mul_le_mul_of_nonneg_right h.1 (by exact_mod_cast b)
  next b =>
    push_cast
    exact mul_le_mul_of_nonpos_right h.2 (by exact_mod_cast (le_of_not_ge b))

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {A : Atlas} {s : Ledger} {o : Claim} {f : Row}

omit [IsFiniteMeasure μ] in
theorem reduce (h : Sized μ) (A : Atlas) (s : Ledger) (f : Row) :
    (f.bid A s:ℝ) ≤ μ.real univ*f.l + (fold μ).real univ*f.r +
      (Mode.credit A f.modes:ℝ) + (Item.credit s f.items:ℝ)/C := by
  have b := floor_mul (select principal f.l + select remainder f.r + Item.credit s f.items)
    (show (0:ℤ) < R by decide)
  rw [bid,Int.cast_add]
  have e := select_le h.main f.l
  have g := select_le h.side f.r
  simp only [Int.cast_add] at b
  rw [← Int.cast_natCast (R := ℝ) C,← R]
  apply le_of_mul_le_mul_right _ rpos
  rw [add_mul,add_mul,div_mul_cancel₀ _ rpos.ne']
  linarith only [e,g,b]

theorem sound (h : Sized μ) (u : Valid μ A) (v : Holds μ s) (t : f.test A s o = true) :
    (f.bid A s:ℝ) ≤ o.value μ := by
  simp only [test,Bool.and_eq_true] at t
  obtain ⟨⟨⟨⟨to',tm⟩,ti⟩,tl⟩,tr⟩ := t
  obtain ⟨a,b,c,d,e⟩ :=
    (Mode.collected h.feasible u tm).join (Claim.bundle h.feasible o)
  obtain ⟨x,y,i,j,k⟩ := (Item.collected h.feasible v ti).both (Claim.duo μ to')
  have L := Claim.main_bound h.feasible c i (o := o) (l := f.l) (n := f.first) tl
  have H := Fund.lower (supported h.feasible) d j (l := f.r) (n := f.other) tr
  apply (reduce h A s f).trans
  rw [neg_div] at k
  unfold Claim.value
  linarith only [L,H,e,k]

end Row
end Ruler170.Focus
open Ruler170.Focus
#check @Row.sound
#print axioms Row.reduce
#print axioms Row.sound
