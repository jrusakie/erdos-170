module

public import Ruler170.SplineWord

/-! División de un cúbico homogéneo en los dos lados de su punto medio. -/

@[expose] public section
open Real Set
namespace Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Borel CosInt Ruler170.Harmonic.Laplace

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

def check : ℕ → Quad → Bool
  | 0,q => q.flat
  | n+1,q => q.flat || (check n q.half && check n q.flip.half)

structure Entry (q : Quad) (j : ℕ) (a b c d : ℤ) : Prop where
  ha : Reads q.a j a
  hb : Reads q.b j b
  hc : Reads q.c j c
  hd : Reads q.d j d

variable {q : Quad} {j n : ℕ} {a b c d : ℤ} {u v : ℝ}

theorem Entry.flip (p : q.Entry j a b c d) : q.flip.Entry j d c b a :=
  ⟨p.hd,p.hc,p.hb,p.ha⟩

theorem Entry.half (p : q.Entry j a b c d) :
    q.half.Entry j (8*a) (12*a+4*b) (6*a+4*b+2*c) (a+b+(c+d)) :=
  ⟨p.ha.scale 8,(p.ha.scale 12).add (p.hb.scale 4),
    ((p.ha.scale 6).add (p.hb.scale 4)).add (p.hc.scale 2),
    (p.ha.add p.hb).add (p.hc.add p.hd)⟩

def Safe (a b c d : ℤ) :=
  ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
    0 ≤ (a:ℝ)*u^3+(b:ℝ)*u^2*v+(c:ℝ)*u*v^2+(d:ℝ)*v^3

theorem join
    (l : Safe (8*a) (12*a+4*b) (6*a+4*b+2*c) (a+b+(c+d)))
    (r : Safe (8*d) (12*d+4*c) (6*d+4*c+2*b) (d+c+(b+a))) : Safe a b c d := by
  intro u v hu hv
  rcases le_total v u with t|t
  · have g := l ((u-v)/2) v (by linarith only [t]) hv
    push_cast at g
    convert g using 1
    ring
  have g := r ((v-u)/2) u (by linarith only [t]) hu
  push_cast at g
  convert g using 1
  ring

theorem Entry.direct (p : q.Entry j a b c d) (hj : j < 200) (t : q.flat = true) :
    Safe a b c d := by
  simp only [flat,Bool.and_eq_true] at t
  obtain ⟨⟨⟨i,k⟩,l⟩,m⟩ := t
  have ha := p.ha.nonneg hj i
  have hb := p.hb.nonneg hj k
  have hc := p.hc.nonneg hj l
  have hd := p.hd.nonneg hj m
  intro u v hu hv
  positivity

theorem Entry.safe (p : q.Entry j a b c d) (hj : j < 200) (t : check n q = true) :
    Safe a b c d := by
  induction n generalizing q a b c d with
  | zero => exact p.direct hj t
  | succ n ih =>
    rw [check,Bool.or_eq_true,Bool.and_eq_true] at t
    rcases t with f|⟨h,k⟩
    · exact p.direct hj f
    exact join (ih p.half h) (ih p.flip.half k)

end Quad
end Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Branches.Trees.Turn.Spline
#check @Quad.Entry.safe
#print axioms Quad.join
#print axioms Quad.Entry.safe
