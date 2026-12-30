module

public import Ruler170.FocusQuad

/-! Lectura de la cúbica de cuatro puntos y de una constante que puede
cambiar en cada cuarto, incluso al tomar una traza en un extremo. -/

@[expose] public section
open Real Set
namespace Ruler170.Focus

noncomputable section

def ink (l a b r u v : ℝ) :=
  u*a+v*b-u*v*((1+u)*(l+b-2*a)+(1+v)*(a+r-2*b))/6

variable {w : Word} {f : ℕ → ℤ} {u v : ℝ} {j k n : ℕ} {z : ℕ → Word} {y : ℤ}

theorem four (p : w.Rep f) (g : w.good = true) (h : j < 1000) :
    Reads w j (f j) ∧ Reads w.next j (f (j+1)) ∧ Reads w.next.next j (f (j+2)) ∧
    Reads w.next.next.next j (f (j+3)) := by
  have t := p.next g
  have s := t.next g
  have d := s.next g
  have a : j < 1002 := by omega
  have b : j+1 < 1002 := by omega
  have c : j+1+1 < 1002 := by omega
  refine ⟨aligned p j,?_,?_,?_⟩
  · simpa only [Word.dropOne,ite_eq_left a] using aligned t j
  · simpa only [Word.dropOne,ite_eq_left a,ite_eq_left b] using aligned s j
  · simpa only [Word.dropOne,ite_eq_left a,ite_eq_left b,ite_eq_left c] using aligned d j

theorem curve_value (p : w.Rep f) (g : w.good = true) (h : j < 1000) (e : u+v=1) :
    (curve w).Value j u v (6*ink (f j) (f (j+1)) (f (j+2)) (f (j+3)) u v) := by
  obtain ⟨l,a,b,r⟩ := four p g h
  have s := (l.add b).sub (a.scale 2)
  have t := (a.add r).sub (b.scale 2)
  have H : (curve w).Entry j _ _ _ _ :=
    ⟨a.scale 6,((a.scale 12).add (b.scale 6)).sub ((s.scale 2).add t),
      ((a.scale 6).add (b.scale 12)).sub (s.add (t.scale 2)),b.scale 6⟩
  refine ⟨_,_,_,_,H,?_⟩
  push_cast
  unfold ink
  rw [show u=1-v by linarith only [e]]
  ring

theorem inspect_nonneg (p : w.Rep f) (h : j < 1000) (t : k < 4)
    (b : inspect n w z = true) (r : Reads (z k) j y) (e : u+v=1)
    (l : (k:ℝ) ≤ 4*v) (a : 4*v ≤ (k:ℝ)+1) :
    0 ≤ ink (f j) (f (j+1)) (f (j+2)) (f (j+3)) u v + y := by
  simp only [inspect,Bool.and_eq_true] at b
  obtain ⟨⟨⟨⟨g,b₀⟩,b₁⟩,b₂⟩,b₃⟩ := b
  have m : checkAt n (curve w) k (z k) = true := by
    interval_cases k
    · exact b₀
    · exact b₁
    · exact b₂
    · exact b₃
  have q := ((curve_value p g h e).quarter e t).offset (r.scale 384) (by ring)
  have d := q.nonneg h m (sub_nonneg.mpr a) (sub_nonneg.mpr l)
  push_cast at d
  linarith only [d]

end
end Ruler170.Focus
open Ruler170.Focus
#check @inspect_nonneg
#print axioms inspect_nonneg
