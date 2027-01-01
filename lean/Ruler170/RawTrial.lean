module

public import Ruler170.RawAxes

/-! Una única integral de cuadrados en una caja fija para cada valor extremo de β. -/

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

def qrow : List ℤ := [15,-30,30,-20,10,-4]
def srow (high : Bool) : List ℤ := if high then [0,2051,-3168] else [0,2271,-3530]
def yrow (high : Bool) : List ℤ := if high then [0,0,678,-1804] else [0,0,745,-1971]
def decay (t : ℝ) := Enclose.eval qrow t / 15
def first (high : Bool) (t : ℝ) := Enclose.eval (srow high) t / 10
def last (high : Bool) (t : ℝ) := Enclose.eval (yrow high) t

theorem rates {t : ℝ} (p : t ∈ Icc (0:ℝ) b₀) (h : Bool) :
    |exp (-2*t)-decay t| ≤ 0.00002 ∧ first h t ∈ Icc (0:ℝ) (230*t) ∧
    last h t ∈ Icc (0:ℝ) (74*t) := by
  have B : t ≤ 0.1602 := p.2.trans (by norm_num [b₀])
  have z := p.1
  constructor
  · have E : |-2*t| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have H := abs_le.mp (Real.exp_bound E (n := 6) (by decide))
    rw [abs_le]
    norm_num [Finset.sum_range_succ,Nat.factorial,abs_of_nonneg z] at H
    norm_num [decay,qrow,Enclose.eval]
    constructor <;> linarith only [H.1,H.2,pow_le_pow_left₀ z B 6]
  cases h <;> norm_num [first,last,srow,yrow,Enclose.eval,mem_Icc]
  · have v : t * (745 - t*1971) ≤ 74 := by nlinarith only [sq_nonneg (3942*t-745)]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith only [z,B,mul_le_mul_of_nonneg_left B z,
      mul_le_mul_of_nonneg_left B (sq_nonneg t),mul_le_mul_of_nonneg_left v z,sq_nonneg t]
  have v : t * (678 - t*1804) ≤ 74 := by nlinarith only [sq_nonneg (3608*t-678)]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith only [z,B,mul_le_mul_of_nonneg_left B z,
    mul_le_mul_of_nonneg_left B (sq_nonneg t),mul_le_mul_of_nonneg_left v z,sq_nonneg t]

def residual (h : Bool) (f g u v : ℝ → ℝ) (t : ℝ) :=
  move f g (decay t) t - project u v (first h t) (last h t)

def Trial (h : Bool) (f g u v : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) b₀, IntegrableOn (fun x ↦ residual h f g u v t x ^ 2) box ∧
    25 * (1.1 * area (residual h f g u v t) + 0.0000071) + fee (first h t) (last h t) ≤
      spare t ^ 2

theorem result {h : Bool} {a : Front} {f g u v : ℝ → ℝ} (p : Gap.Ends a)
    (c : Pair a f g) (d : Directions u v) (w : Trial h f g u v) : Raw a := by
  intro t ht
  have P : t ∈ Icc (0:ℝ) b₀ := ⟨ht.1.le,ht.2.le.trans c.knot⟩
  obtain ⟨e,l,r⟩ := rates P h
  obtain ⟨i,k⟩ := w _ P
  apply d.correct (screen_ok _ _ _ _) P l r
  exact (add_le_add_left (mul_le_mul_of_nonneg_left
    (c.integrate p ht e (d.ok _ _) (d.inside _ _) i) (by norm_num : (0:ℝ) ≤ 25)) _).trans k

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.rates
#check @RawPrice.result
#print axioms RawPrice.rates
#print axioms RawPrice.result
