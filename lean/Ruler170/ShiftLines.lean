module

public import Ruler170.ShiftFit

/-! Dos pruebas de Bernstein para las rectas opuestas en cada celda ampliada. -/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets.Ranges
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section

namespace Spline
open Ruler170.Affine.Spill

structure Line where
  c : ℤ
  m : ℤ
deriving DecidableEq

def line (r : Line) (x : ℝ) := (r.c:ℝ)/10^4 + (r.m:ℝ)/10^4*x

def shiftLine (r : Line) (i : ℕ) :=
  [r.c*10^86 + r.m*i*10^41 - 10^92,r.m*10^86]

theorem line_eq (r : Line) (i : ℕ) (x : ℝ) :
    E (shiftLine r i) (x-edge i) = 10^90 * line r x - 10^92 := by
  norm_num [shiftLine,E,val,line,edge,B]
  ring

structure Zone where
  lo : ℕ
  hi : ℕ
  lower : Line
  upper : Line
deriving DecidableEq

def start (i : ℕ) := edge (tick i)

theorem start_eq (i : ℕ) : start i = (i:ℝ) / 100 := by
  unfold start tick edge B
  push_cast
  ring

def examine (p : List ℤ) (width : ℕ) :=
  decide (p.length ≤ 60) && check p width (10^92-10^75)

def active (a p : Pulse) (u : Zone) :=
  decide (p.1 ≤ tick (u.lo-5)) || decide (tick (u.hi+5) ≤ a.1) ||
    (examine (add a.2 (shiftLine u.lower a.1)) (p.1-a.1) &&
     examine (add a.2 (mul (-1) (shiftLine u.upper a.1))) (p.1-a.1))

theorem examine_ok {p : List ℤ} {w : ℕ} {y : ℝ} (h : examine p w = true)
    (l : edge w ≤ 2) (e : y ∈ Icc (0:ℝ) (edge w)) :
    |E p y| ≤ (10:ℝ)^92 - 10^74 := by
  rw [examine,Bool.and_eq_true,decide_eq_true_eq] at h
  have H := check_ok l h.2 e
  have R := (pow_le_pow_left₀ (by norm_num) (by norm_num : (4:ℝ) ≤ 8) _).trans
    (Caps.finite _ h.1)
  push_cast at H
  linarith only [H,R]

def localTest (u : Zone) (x : ℝ) :=
  x ∈ Ioo (start u.lo-0.05) (start u.hi+0.05)

theorem active_bound {a p : Pulse} (i : a.1 ≤ p.1) (n : p.1 ≤ stop)
    {u : Zone} (c : 5 ≤ u.lo) (h : active a p u = true)
    {x : ℝ} (e : localTest u x) (l : edge a.1 ≤ x) (r : x < edge p.1) :
    -(10^90 * line u.lower x) + 10^74 ≤ E a.2 (x-edge a.1) ∧
      E a.2 (x-edge a.1) ≤ 10^90 * line u.upper x - 10^74 := by
  simp only [active,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with (h|h)|h
  · have R : x < start (u.lo-5) := r.trans_le (edge_le.mpr h)
    have J := e.1
    rw [start_eq,Nat.cast_sub c] at R
    rw [start_eq] at J
    norm_num at R
    linarith only [R,J]
  · have R : start (u.hi+5) ≤ x := (edge_le.mpr h).trans l
    have J := e.2
    rw [start_eq,Nat.cast_add] at R
    rw [start_eq] at J
    norm_num at R
    linarith only [R,J]
  have I : edge (p.1-a.1) ≤ 2 := by
    rw [← end_value,edge_le]
    exact (Nat.sub_le _ _).trans n
  have Y : x-edge a.1 ∈ Icc (0:ℝ) (edge (p.1-a.1)) := by
    rw [edge_sub i]
    exact ⟨sub_nonneg.mpr l,by linarith only [r]⟩
  have L := (abs_le.mp (examine_ok h.1 I Y)).1
  have R := (abs_le.mp (examine_ok h.2 I Y)).2
  rw [E_add,line_eq] at L
  rw [E_add,E_mul,Int.cast_neg,Int.cast_one,line_eq] at R
  constructor <;> linarith only [L,R]

end Spline

end
end Ruler170.Jets.Ranges
open Ruler170.Jets.Ranges
#check @Spline.line_eq
#check @Spline.examine_ok
#check @Spline.active_bound
#print axioms Spline.line_eq
#print axioms Spline.examine_ok
#print axioms Spline.active_bound
