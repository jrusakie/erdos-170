module

public import Ruler170.RawScale

/-! La verificación por intervalos de impulsos se traduce a alturas y errores de producto. -/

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

def unity : Vec := [divE]

theorem unity_ok (x : ℝ) : expPoly unity x = 1 := by
  norm_num [expPoly,unity,divE,factor,Enclose.eval]

def walls (l r c : ℕ) : List Wall := [⟨l,r,c*3628800*10^14⟩]

def delta (U : Track) (s : Shape) (p : Vec) :=
  Polygon.diff (GapNumeric.timesInt factor U) (s.code p)

theorem bound {U : Track} {l r c : ℕ} (e : Verified U (walls l r c))
    {x : ℝ} (h : x ∈ Icc (l/100:ℝ) (r/100:ℝ)) :
    |Jets.read U.seq x| ≤ (big:ℝ)*c/10^7 := by
  have H := e ⟨l,r,c*3628800*10^14⟩ List.mem_cons_self x (show
      x ∈ Icc (Spline.start l) (Spline.start r) by rwa [Spline.start_eq,Spline.start_eq])
  change |Jets.read U.seq x / (10:ℝ)^180| + 4e-12 ≤ ((c*3628800*10^14:ℕ):ℝ)/100 at H
  rw [abs_div,abs_of_pos (by positivity : 0 < (10:ℝ)^180)] at H
  push_cast at H
  norm_num [big,factor]
  linarith only [H]

theorem height {s : Shape} {c : ℕ} (a : s.safe unity = true)
    (e : Verified (s.code unity) (walls 10 106 c))
    {x : ℝ} (h : x ∈ Icc (0.1:ℝ) 1.06) :
    |s.val x| ≤ (c:ℝ)/10^7 + 1e-10 := by
  have H := bound (x := x) e (by norm_num at h ⊢; exact h)
  have D := s.code_ok a (x := x) ⟨by linarith only [h.1],by linarith only [h.2]⟩
  rw [unity_ok] at D
  norm_num [big,factor] at D H
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp H,abs_le.mp D]

theorem error {s : Shape} {p : Vec} {U : Track} {l r c : ℕ} (a : s.safe p = true)
    (e : Verified (delta U s p) (walls l r c))
    {x : ℝ} (h : x ∈ Icc (l/100:ℝ) (r/100:ℝ)) (m : x ∈ Icc (0:ℝ) 2) :
    |Law.actual U x - expPoly p x * s.val x| ≤ (c:ℝ)/10^7 + 1e-10 := by
  have H := bound e h
  have D := s.code_ok a m
  rw [delta,Polygon.difference,Law.times_read] at H
  norm_num [big,factor] at D H
  rw [Law.actual,abs_le]
  constructor <;> linarith only [abs_le.mp H,abs_le.mp D]

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.bound
#check @RawPrice.height
#check @RawPrice.error
#print axioms RawPrice.bound
#print axioms RawPrice.height
#print axioms RawPrice.error
