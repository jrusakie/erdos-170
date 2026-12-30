module

public import Ruler170.NearLevels

/-! Lectura de los dos saltos del primer perfil en el nudo móvil. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace NearPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact

open RawPrice


structure Data (u : Front) (s : Setup) : Prop where
  levels : Levels u s
  pair : Pair u s.f.val s.g.val
  early : s.f.a = []
  late : s.g.e = []
  axis : arrow s = proxy
  tables : Tables s

theorem data_low : Data (basis (-0.004679)) lowSetup :=
  ⟨levels_of (by rfl),low_pair,rfl,rfl,rfl,low_tables⟩

theorem data_high : Data (basis 0.006212) highSetup :=
  ⟨levels_of (by rfl),high_pair,rfl,rfl,rfl,high_tables⟩

def em (u : Front) (x : ℝ) := (√(Borel.weight u.b x))⁻¹
def ep (u : Front) (x : ℝ) := √(Borel.weight u.b x)
def headTerm (u : Front) (x : ℝ) := if u.b ≤ x then 1/u.m * em u x else 0
def fall (u : Front) (t x : ℝ) :=
  -(if u.b ≤ x-t then u.adjusted.val (x-t) * em u x else 0)
def rise (u : Front) (t x : ℝ) := u.shape.val (x+t) * ep u x
def echo (u : Front) (t x : ℝ) := u.shape.val (t-x) * ep u x

theorem attenuate {x y a b r : ℝ} (h : |x-y| ≤ 1e-10) (q : |y| ≤ r)
    (e : |a-b| ≤ 6e-6) (p : |a| ≤ 15) :
    |x*a-y*b| ≤ 1.5e-9 + r * 6e-6 := by
  rw [show x*a-y*b = (x-y)*a + y*(a-b) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul h p (abs_nonneg _) (by norm_num))
    (mul_le_mul q e (abs_nonneg _) ((abs_nonneg _).trans q))).trans (by linarith)

theorem step_err {u : Front} {s : Setup} (d : Data u s)
    {x y a b z r : ℝ} (h : |x-y| ≤ 1e-10) (q : |y| ≤ r)
    (e : |a-b| ≤ 6e-6) (p : |a| ≤ 15) :
    |(if u.b ≤ z then x*a else 0) - (if b₀ ≤ z then y*b else 0)| ≤
      (1.5e-9 + r * 6e-6) + (r+1)*15*strip u.b z := by
  have P := (abs_nonneg _).trans q
  unfold strip
  by_cases K : b₀ ≤ z
  · rw [ite_eq_left K,ite_eq_left (d.pair.knot.trans K),
      indicator_of_notMem (show z ∉ Ico u.b b₀ from fun h ↦ h.2.not_ge K),mul_zero,add_zero]
    exact attenuate h q e p
  rw [ite_eq_right K]
  by_cases A : u.b ≤ z
  · rw [ite_eq_left A,sub_zero,indicator_of_mem (show z ∈ Ico u.b b₀ from ⟨A,lt_of_not_ge K⟩),
      abs_mul,mul_one]
    have X := (abs_sub_abs_le_abs_sub x y).trans h
    exact (mul_le_mul (show |x| ≤ r+1 by linarith) p (abs_nonneg _) (by positivity)).trans
      (le_add_of_nonneg_left (by positivity))
  rw [ite_eq_right A,sub_zero,abs_zero,
    indicator_of_notMem (show z ∉ Ico u.b b₀ from fun h ↦ A h.1),mul_zero]
  positivity

variable {u : Front} {s : Setup} (d : Data u s) {x t : ℝ}

theorem Data.weights (d : Data u s) (h : x ∈ window) : WeightFit u.b x :=
  weighted_fit d.pair.knot d.pair.narrow h

theorem em_nn (u : Front) (x : ℝ) : 0 ≤ em u x := inv_nonneg.mpr (sqrt_nonneg _)

theorem Data.head (d : Data u s) (h : x ∈ window) :
    |headTerm u x - start x| ≤ 0.000005 + 30*strip u.b x := by
  have W := d.weights h
  have A := step_err d (z := x) d.levels.mass (by norm_num [baseN,denom] : |(baseN:ℝ)/denom| ≤ 0.65)
    W.down ((abs_of_nonneg (em_nn u x)).trans_le W.downCap)
  change |headTerm u x - start x| ≤ _ at A
  linarith only [A,strip_nn u.b x]

end NearPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @NearPrice.data_low
#check @NearPrice.data_high
#check @NearPrice.step_err
#check @NearPrice.Data.head
#print axioms NearPrice.data_low
#print axioms NearPrice.data_high
#print axioms NearPrice.step_err
#print axioms NearPrice.Data.head
