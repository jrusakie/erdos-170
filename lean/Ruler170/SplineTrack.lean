module

public import Ruler170.SplineCube

/-! Suma de minorantes cúbicos con dos trazas en cada nudo. -/

@[expose] public section
open Real Set
namespace Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Borel CosInt Ruler170.Harmonic.Laplace

structure Track where
  value : Panel
  bend : Panel

namespace Track

def line (p : Panel) : Track := ⟨p,flatPanel (.const 0)⟩
def smooth (v w : Word) : Track := ⟨flatPanel v,flatPanel w⟩
def add (t z : Track) : Track := ⟨plus t.value z.value, plus t.bend z.bend⟩

def quad (t : Track) : Quad :=
  let a := t.value 0
  let b := tailWord (t.value 1)
  let c := t.bend 0
  let d := tailWord (t.bend 1)
  ⟨a, ((a.scale 2).add b).sub ((c.scale 2).add d),
    (a.add (b.scale 2)).sub (c.add (d.scale 2)), b⟩

def check (t : Track) (n : ℕ) :=
  good (t.value 1) && good (t.bend 1) && Quad.check n t.quad

noncomputable section

def Under (t : Track) (f : ℝ → ℝ) : Prop :=
  ∃ l k : ℕ → ℕ → ℤ, (∀ p, (t.value p).Rep (l p)) ∧ (∀ p, (t.bend p).Rep (k p)) ∧
    ∀ x j, CellAt x j → ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u+v=1 →
    u * tick j + v * tick (j+1) = x →
    u * (l 0 j:ℝ) + v * (l 1 (j+1):ℝ) ≤
      (S:ℝ)*f x + u*v*((1+u)*(k 0 j:ℝ)+(1+v)*(k 1 (j+1):ℝ))

variable {t z : Track} {f g : ℝ → ℝ} {w : Panel}

theorem linear (a : Minor w f) : (line w).Under f := by
  obtain ⟨l,r,h⟩ := a
  refine ⟨l,fun _ _ ↦ 0,r,fun _ ↦ Word.rep_const 0,?_⟩
  intro x j hx u v i k e c
  simpa only [Int.cast_zero,mul_zero,zero_add,add_zero] using h x j hx u v i k e c

theorem Under.add (p : t.Under f) (q : z.Under g) :
    (t.add z).Under (fun x ↦ f x + g x) := by
  obtain ⟨l,k,a,b,h⟩ := p
  obtain ⟨d,r,e,m,v⟩ := q
  refine ⟨fun i j ↦ l i j+d i j,fun i j ↦ k i j+r i j,
    fun i ↦ (a i).add (e i),fun i ↦ (b i).add (m i),?_⟩
  intro x j hx u w i y s c
  simp only [Int.cast_add]
  linear_combination h x j hx u w i y s c + v x j hx u w i y s c

theorem Under.weaken (p : t.Under f) (h : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ g x) :
    t.Under g := by
  obtain ⟨l,k,a,b,m⟩ := p
  refine ⟨l,k,a,b,?_⟩
  intro x j hx u w i y s c
  have h₀ : x ∈ Icc (0:ℝ) 1 := by
    have e : (j:ℝ)+1 ≤ 200 := by exact_mod_cast hx.bound
    have r := hx.range
    unfold tick at r
    push_cast at r
    constructor <;> linarith only [e,r.1,r.2,Nat.cast_nonneg (α := ℝ) j]
  exact (m x j hx u w i y s c).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (h x h₀) pos.le) _)

theorem Under.nonneg {n : ℕ} (p : t.Under f) (test : t.check n = true) :
    ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x := by
  intro x hx
  obtain ⟨j,hj⟩ := covered hx
  obtain ⟨a,b,d,e,h⟩ := p
  simp only [check,Bool.and_eq_true] at test
  obtain ⟨⟨g,i⟩,q⟩ := test
  have A := aligned (d 0) j
  have B := neighbour (d 1) g hj.bound
  have C := aligned (e 0) j
  have D := neighbour (e 1) i hj.bound
  have r : t.quad.Entry j (a 0 j)
      (2*a 0 j + a 1 (j+1) - (2*b 0 j+b 1 (j+1)))
      (a 0 j + 2*a 1 (j+1) - (b 0 j+2*b 1 (j+1))) (a 1 (j+1)) :=
    ⟨A,((A.scale 2).add B).sub ((C.scale 2).add D),
      (A.add (B.scale 2)).sub (C.add (D.scale 2)),B⟩
  let v := (x-tick j)/(tick (j+1)-tick j)
  have w : 0 < tick (j+1)-tick j := by rw [tick_step]; norm_num
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hj.range.1) w.le
  have hu : 0 ≤ 1-v := sub_nonneg.mpr ((div_le_one w).mpr (by linarith only [hj.range.2]))
  have eq : (1-v)*tick j+v*tick (j+1) = x := by
    unfold v; field_simp; ring
  have l := r.safe hj.bound q (1-v) v hu hv
  push_cast at l
  apply nonneg_of_mul_nonneg_right _ pos
  linear_combination l + h x j hj (1-v) v hu hv (by ring) eq

end
end Track
end Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Branches.Trees.Turn.Spline
#check @Track.Under.nonneg
#print axioms Track.linear
#print axioms Track.Under.add
#print axioms Track.Under.nonneg
