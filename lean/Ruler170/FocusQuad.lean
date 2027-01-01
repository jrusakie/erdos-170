module

public import Ruler170.FocusWord

/-! Certificación de un polinomio cúbico en un cuarto de segmento.
La elección de la traza en un salto se hará al fijar el cuarto. -/

@[expose] public section
open Real Set
namespace Ruler170.Focus
namespace Quad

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

theorem Entry.direct (p : q.Entry j a b c d) (hj : j < 1000) (t : q.flat = true) :
    Safe a b c d := by
  simp only [flat,Bool.and_eq_true] at t
  obtain ⟨⟨⟨i,k⟩,l⟩,m⟩ := t
  have ha := p.ha.nonneg hj (by decide) i
  have hb := p.hb.nonneg hj (by decide) k
  have hc := p.hc.nonneg hj (by decide) l
  have hd := p.hd.nonneg hj (by decide) m
  intro u v hu hv
  positivity

theorem Entry.safe (p : q.Entry j a b c d) (hj : j < 1000) (t : check n q = true) :
    Safe a b c d := by
  induction n generalizing q a b c d with
  | zero => exact p.direct hj t
  | succ n ih =>
    rw [check,Bool.or_eq_true,Bool.and_eq_true] at t
    rcases t with f|⟨h,k⟩
    · exact p.direct hj f
    exact join (ih p.half h) (ih p.flip.half k)

def Value (q : Quad) (j : ℕ) (u v r : ℝ) : Prop :=
  ∃ a b c d : ℤ, q.Entry j a b c d ∧
    (a:ℝ)*u^3+(b:ℝ)*u^2*v+(c:ℝ)*u*v^2+(d:ℝ)*v^3 = r

variable {r : ℝ}

theorem Value.half (p : q.Value j u v r) :
    q.half.Value j (u-v) (2*v) (8*r) := by
  obtain ⟨_,_,_,_,h,rfl⟩ := p
  refine ⟨_,_,_,_,h.half,?_⟩
  push_cast
  ring

theorem Value.flip (p : q.Value j u v r) :
    q.flip.Value j v u r := by
  obtain ⟨_,_,_,_,h,rfl⟩ := p
  refine ⟨_,_,_,_,h.flip,?_⟩
  ring

theorem Value.right (p : q.Value j u v r) :
    q.right.Value j (2*u) (v-u) (8*r) := p.flip.half.flip

theorem Value.quarter (p : q.Value j u v r) (s : u+v=1) {k : ℕ} (h : k < 4) :
    (q.quarter k).Value j (k+1-4*v) (4*v-k) (64*r) := by
  interval_cases k
  · norm_num [Quad.quarter]
    convert p.half.half using 1 <;> linarith only [s]
  · norm_num [Quad.quarter]
    convert p.half.right using 1 <;> linarith only [s]
  · norm_num [Quad.quarter]
    convert p.right.half using 1 <;> linarith only [s]
  · norm_num [Quad.quarter]
    convert p.right.right using 1 <;> linarith only [s]

theorem Value.offset (p : q.Value j u v r) {w : Word} {x : ℤ} (d : Reads w j x)
    (s : u+v=1) : (q.offset w).Value j u v (r+x) := by
  obtain ⟨_,_,_,_,h,rfl⟩ := p
  have t := d.scale 3
  have m : (q.offset w).Entry j _ _ _ _ :=
    ⟨h.ha.add d,h.hb.add t,h.hc.add t,h.hd.add d⟩
  refine ⟨_,_,_,_,m,?_⟩
  push_cast
  rw [show u=1-v by linarith only [s]]
  ring

theorem Value.nonneg (p : q.Value j u v r) (hj : j < 1000) (t : check n q = true)
    (i : 0 ≤ u) (k : 0 ≤ v) : 0 ≤ r := by
  obtain ⟨_,_,_,_,h,rfl⟩ := p
  exact h.safe hj t u v i k

end Quad
end Ruler170.Focus
open Ruler170.Focus
#print axioms Quad.Value.quarter
#print axioms Quad.Value.offset
#print axioms Quad.Value.nonneg
