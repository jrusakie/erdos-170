module

public import Ruler170.TauStencil

/-! El pulso conserva sus dos transiciones, sin interpolar a través del corte. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section

namespace Ruler170.Wirtinger.Trace
open Ruler170.Forms Ruler170.Spectral Ruler170.Borel
open Ruler170.Stationary (b₀)

namespace Tau

open Panels.Cubic (orbit upSeed downSeed up_ok down_ok)

def boundaryExp : Ball := ⟨72586275768091451556580909,10^11⟩

theorem boundaryExp_ok : Enc boundaryExp (exp (-2*b₀)) := by
  have E := abs_le.mp (Real.exp_bound (x := -2*b₀) (by norm_num [b₀]) (n := 15) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial,b₀] at E
  norm_num [Enc,abs_le,boundaryExp,base,b₀]
  constructor <;> linarith only [E.1,E.2]

def invEight := solve (exactInt 1) (times 8 mesh) 200

theorem invEight_ok : Enc invEight (1/(8*dx)) := by
  have a := exact_ok 1
  have e := mesh_ok.times 8
  rw [Int.cast_one] at a
  rw [Int.cast_ofNat] at e
  apply a.quot e (mul_pos (by norm_num) dx_pos)
  norm_num [dx,b₀]

def dropExp (n : ℕ) : Ball := ⟨orbit downSeed n,100000000⟩

theorem dropExp_ok {n : ℕ} (p : n < 2831) :
    Enc (dropExp n) (exp (-2*dx)^n) := by
  rw [← exp_nat_mul]
  exact down_ok.finite p

def crossExp (k : ℤ) (n : ℕ) :=
  (times 2 (times k mesh-boundary)-exactInt 1)*boundaryExp + dropExp n

theorem crossExp_ok {n : ℕ} (l : 239 ≤ n) (h : n < 2831) :
    Enc (crossExp n n) (stopExp (n*dx)) := by
  have le : (239:ℝ) ≤ n := by exact_mod_cast l
  have p := crossing.2.le.trans (mul_le_mul_of_nonneg_right le dx_pos.le)
  have f := (((mesh_ok.times n).sub boundary_ok).times 2).sub (exact_ok 1)
  rw [Int.cast_ofNat,Int.cast_natCast,Int.cast_one] at f
  have e := dropExp_ok h
  rw [← exp_nat_mul,show (n:ℝ)*(-2*dx) = -2*((n:ℝ)*dx) by ring] at e
  rw [stopExp,ite_eq_left p]
  exact (f.mul boundaryExp_ok).add e

def delta := (Ball.mk downSeed 100 - exactInt 2 + Ball.mk upSeed 100)*invEight
def pulse (d : ℕ) :=
  if d ≤ 237 then exactInt 0 else
  if d = 238 then crossExp 239 239 * invEight else
  if d = 239 then (crossExp 240 240 - times 2 (crossExp 239 239))*invEight else
  dropExp d * delta

theorem delta_ok : Enc delta ((exp (-2*dx)-2+exp (2*dx))/(8*dx)) := by
  have f : Enc ⟨downSeed,100⟩ (exp (-2*dx)) := by
    change |(downSeed:ℝ) - base*exp (-2*dx)| ≤ ((100:ℤ):ℝ)
    rw [Int.cast_ofNat]
    exact down_ok.accurate
  have g : Enc ⟨upSeed,100⟩ (exp (2*dx)) := by
    change |(upSeed:ℝ) - base*exp (2*dx)| ≤ ((100:ℤ):ℝ)
    rw [Int.cast_ofNat]
    exact up_ok.accurate
  have v := exact_ok 2
  rw [Int.cast_ofNat] at v
  rw [← mul_one_div]
  exact ((f.sub v).add g).mul invEight_ok

theorem pulse_ok (d : Cell) : Enc (pulse d.val) (pulseCell d.val) := by
  have s := crossExp_ok (n := 239) le_rfl (by decide)
  have t := crossExp_ok (n := 240) (by decide) (by decide)
  rw [Nat.cast_ofNat] at s t
  rw [pulse,pulseCell]
  split
  · simpa only [Int.cast_zero] using exact_ok 0
  split
  · rw [← mul_one_div]
    exact s.mul invEight_ok
  split
  · have v := s.times 2
    rw [Int.cast_ofNat] at v
    rw [← mul_one_div]
    exact (t.sub v).mul invEight_ok
  rw [mul_div_assoc]
  exact (dropExp_ok (n := d.val) (by omega)).mul delta_ok

end Tau
end Ruler170.Wirtinger.Trace
open Ruler170.Wirtinger.Trace.Tau
#check @pulse_ok
#print axioms boundaryExp_ok
#print axioms crossExp_ok
#print axioms pulse_ok
