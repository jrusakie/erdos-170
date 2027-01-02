module

public import Ruler170.RawPulses

/-! Cinco piezas de polinomio con valor derecho en los nudos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace RawPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Jets

structure Shape where
  a : Vec
  b : Vec
  c : Vec
  d : Vec
  e : Vec

namespace Shape
variable (s : Shape)

def val (x : ℝ) :=
  if x < b₀ then ev s.a x else if x < 2*b₀ then ev s.b x else
  if x < 1-b₀ then ev s.c x else if x < 1 then ev s.d x else ev s.e x

def code (p : Vec) : Track := Track.start
  [pulse p [] s.a 0,pulse p s.a s.b knot,pulse p s.b s.c (knot+knot),
    pulse p s.c s.d (B-knot),pulse p s.d s.e B]

def safe (p : Vec) :=
  decide ((changeRow p [] s.a).length ≤ 60 ∧ (changeRow p s.a s.b).length ≤ 60 ∧
    (changeRow p s.b s.c).length ≤ 60 ∧ (changeRow p s.c s.d).length ≤ 60 ∧
    (changeRow p s.d s.e).length ≤ 60)

theorem jump_sum {x : ℝ} (h : 0 ≤ x) :
    jump 0 [] s.a x + (jump knot s.a s.b x + (jump (knot+knot) s.b s.c x +
      (jump (B-knot) s.c s.d x + jump B s.d s.e x))) = s.val x := by
  have E : ev [] x = 0 := by simp [ev,Enclose.eval]
  have C : edge (B-knot) = 1-b₀ := by norm_num [B,knot,edge,b₀]
  have G : b₀ ∈ Icc (0:ℝ) 0.17 := by norm_num [b₀]
  simp only [jump,show edge 0 = 0 by simp [edge],ite_eq_left h,E,sub_zero,val,
    point_add,knot_eq,C,edge_end,show b₀+b₀=2*b₀ by ring]
  have A : b₀ ≤ 2*b₀ := by linarith only [G.1]
  have J : 2*b₀ ≤ 1-b₀ := by linarith only [G.2]
  have L : 1-b₀ ≤ 1 := by linarith only [G.1]
  rcases lt_or_ge x b₀ with a|a
  · have j := a.trans_le A
    have l := j.trans_le J
    simp [a,a.not_ge,j.not_ge,l.not_ge,(l.trans_le L).not_ge]
  simp only [ite_eq_right a.not_gt,ite_eq_left a]
  rcases lt_or_ge x (2*b₀) with j|j
  · have l := j.trans_le J
    simp [j,j.not_ge,l.not_ge,(l.trans_le L).not_ge]
  simp only [ite_eq_right j.not_gt,ite_eq_left j]
  rcases lt_or_ge x (1-b₀) with l|l
  · simp [l,l.not_ge,(l.trans_le L).not_ge]
  simp only [ite_eq_right l.not_gt,ite_eq_left l]
  rcases lt_or_ge x 1 with t|t
  · simp [t,t.not_ge]
  simp [t,t.not_gt]

theorem code_ok {p : Vec} (e : s.safe p = true) {x : ℝ} (h : x ∈ Icc (0:ℝ) 2) :
    |Jets.read (s.code p).seq x - big*expPoly p x*s.val x| ≤ 5e60 := by
  rw [safe,decide_eq_true_eq] at e
  obtain ⟨a,b,c,d,k⟩ := e
  have A := abs_le.mp (pulse_ok _ _ _ 0 h.2 a)
  have D := abs_le.mp (pulse_ok _ _ _ knot h.2 b)
  have F := abs_le.mp (pulse_ok _ _ _ (knot+knot) h.2 c)
  have G := abs_le.mp (pulse_ok _ _ _ (B-knot) h.2 d)
  have H := abs_le.mp (pulse_ok _ _ _ B h.2 k)
  simp only [code,Track.start,read_cons,read_nil,add_zero,← s.jump_sum h.1,abs_le]
  constructor <;> linarith only [A,D,F,G,H]

end Shape

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.Shape.jump_sum
#check @RawPrice.Shape.code_ok
#print axioms RawPrice.Shape.jump_sum
#print axioms RawPrice.Shape.code_ok
