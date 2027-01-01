module

public import Ruler170.FocusBalance

/-! Una proyección excluye uno o dos trozos de un sector.
Se comprueba una desigualdad estricta en los extremos del intervalo radial.
No hay elección de argumento ni singularidad en el origen. -/

@[expose] public section
open Real MeasureTheory Measure Set
namespace Ruler170.Focus
open Ruler170.Harmonic Ruler170.Harmonic.Laplace SparseRulers

namespace Zone

def excludes (w : Zone) (v : Vec) (m : ℤ) : Bool :=
  let d := if 0 < m then w.h else w.l
  let k := (-m*R)/d+1
  decide (-m*R < k*w.l ∧ -m*R < k*w.h) && Vec.slope w.p w.q v.opp k

theorem excluded {w : Zone} {v : Vec} {m : ℤ} {z : ℂ}
    (h : w.Inside z) (u : (m:ℝ) ≤ v.lin z) (e : w.excludes v m = true) : False := by
  let d := if 0 < m then w.h else w.l
  let k := (-m*R)/d+1
  change (decide (-m*R < k*w.l ∧ -m*R < k*w.h) && Vec.slope w.p w.q v.opp k) = true at e
  rw [Bool.and_eq_true,decide_eq_true_eq] at e
  have E := Vec.slope_le e.2 h.2.2.1 h.2.2.2
  rw [Vec.opp_lin] at E
  have H := mul_le_mul_of_nonneg_right (E.trans (neg_le_neg u)) rpos.le
  rcases le_total 0 (k:ℝ) with a | a
  · have s : -(m:ℝ)*R < (k:ℝ)*w.l := by exact_mod_cast e.1.1
    linarith only [s,H,mul_le_mul_of_nonneg_left h.1 a]
  have s : -(m:ℝ)*R < (k:ℝ)*w.h := by exact_mod_cast e.1.2
  linarith only [s,H,mul_le_mul_of_nonpos_left h.2.1 a]

theorem left {w : Zone} {v p : Vec} {m : ℤ} {z : ℂ}
    (h : w.Inside z) (u : (m:ℝ) ≤ v.lin z) (e : ({w with q := p}).excludes v m = true) :
    0 ≤ p.det z := by
  by_contra! a
  exact excluded (w := {w with q := p}) ⟨h.1,h.2.1,h.2.2.1,a.le⟩ u e

theorem right {w : Zone} {v q : Vec} {m : ℤ} {z : ℂ}
    (h : w.Inside z) (u : (m:ℝ) ≤ v.lin z) (e : ({w with p := q}).excludes v m = true) :
    q.det z ≤ 0 := by
  by_contra! a
  exact excluded (w := {w with p := q}) ⟨h.1,h.2.1,a.le,h.2.2.2⟩ u e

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

def check (w : Zone) (v : Vec) (m : ℤ) : Slice → Bool
  | left p => ({w with q := p}).excludes v m
  | right q => ({w with p := q}).excludes v m
  | both p q => ({w with q := p}).excludes v m && ({w with p := q}).excludes v m
  | void => w.excludes v m

theorem sound {w : Zone} {v : Vec} {m : ℤ} {z : ℂ} {s : Slice}
    (h : w.Inside z) (u : (m:ℝ) ≤ v.lin z) (e : s.check w v m = true) :
    (s.result w).Inside z := by
  cases s with
  | left p => exact ⟨h.1,h.2.1,Zone.left h u e,h.2.2.2⟩
  | right q => exact ⟨h.1,h.2.1,h.2.2.1,Zone.right h u e⟩
  | both p q =>
    rw [check,Bool.and_eq_true] at e
    exact ⟨h.1,h.2.1,Zone.left h u e.1,Zone.right h u e.2⟩
  | void => exact (Zone.excluded h u e).elim

end Slice
end Ruler170.Focus
open Ruler170.Focus
#print axioms Zone.excluded
#print axioms Slice.sound
