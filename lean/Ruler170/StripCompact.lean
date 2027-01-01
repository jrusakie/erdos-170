module

public import Ruler170.StripFace

/-! Unión de intervalos contiguos y recuperación del precio en la frecuencia angular original. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter Finset
open scoped Topology
namespace Strip

def onRange (p : List ℤ) (l r : End) :=
  ∀ ⦃t : ℝ⦄, t ∈ Set.Icc l.point r.point → 0 ≤ eval p t

theorem onRange.join {p : List ℤ} {l m r : End} (h : onRange p l m) (k : onRange p m r) :
    onRange p l r := by
  intro t ht
  exact (le_total t m.point).elim (fun u ↦ h ⟨ht.1,u⟩) (fun u ↦ k ⟨u,ht.2⟩)

theorem certified {p : List ℤ} {l r : End} (h : certify l r p = true) : onRange p l r :=
  fun _ ↦ certify_ok h

theorem Face.segment (f : Face) (q : Trio) (l : ℤ)
    (e : f.matchesGrid q l = true) {g : ℝ → ℝ} {a b : ℝ} {u v : End}
    (j : u.point = a) (k : v.point = b) (s : ∀ t, eval f.beam t = f.den*g t)
    (m : onRange f.lo u v) (n : onRange f.hi u v) :
    ∀ t ∈ Set.Icc a b, q.priced t (g t) (price l) := by
  subst a b
  exact fun _ h ↦ f.priced q l e (s _) (m h) (n h)

def tip (q : Trio) (D : ℝ) (Z : ℕ) (L : ℝ) :=
  ∀ t ∈ Set.Icc ((D/Z)^2) (min (2.5*(D/Z)^2) 1), q.priced t (shade (t/(D/Z)^2)) L

def cap (q : Trio) (D : ℝ) (Z : ℕ) (L : ℝ) :=
  ∀ t ∈ Set.Icc (2.5*(D/Z)^2) 1, q.priced t 0.316 L

theorem compact {q : Trio} {p : Panel} {D L : ℝ} {Z : ℕ}
    (s : p.Sound) (b : p.modulus 0 ≤ 1.1) (v : q.valid p Z = true)
    (d : 0 < D) (j : tip q D Z L) (k : cap q D Z L) :
    ∀ x ∈ Set.Icc D (Z:ℝ), Approx p D x L := by
  intro x h
  have H := d.trans_le h.1
  have B := H.trans_le h.2
  have V : x/Z ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one B).mpr h.2⟩
  have U : (D/Z)^2 ≤ (x/Z)^2 := pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right h.1 B.le) _
  have W : (x/Z)^2 ≤ 1 := pow_le_one₀ V.1 V.2
  have E : Z*(x/Z) = x := mul_div_cancel₀ _ B.ne'
  have P : q.priced ((x/Z)^2) (gate D x) L := by
    rcases le_total ((x/Z)^2) (2.5*(D/Z)^2) with c|c
    · have R : (x/Z)^2/(D/Z)^2 = (x/D)^2 := by field_simp
      apply q.down (j _ ⟨U,le_min c W⟩) (sq_nonneg _)
      rw [R]
      apply gate_shade d h.1
      rw [← R]
      exact (div_le_iff₀ (by positivity)).mpr c
    exact q.down (k _ ⟨c,W⟩) (sq_nonneg _) (gate_high _ _)
  have G := q.result s b v d (E.symm ▸ h.1 : D ≤ Z*(x/Z)) V (by rw [E];exact P)
  rwa [E] at G

end Strip

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Strip.Face.segment
#check @Ruler170.FinitePoly.Strip.compact
#print axioms Ruler170.FinitePoly.Strip.Face.segment
#print axioms Ruler170.FinitePoly.Strip.compact
