module

public import Ruler170.EncloseChord

/-!
# Oscillation estimate at a single cell, including the discontinuity at one
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

noncomputable section

def cost (h t x : ℝ) :=
  (1+t)*inc g h x + fee h t x + loss h t + 0.000002

variable {h t : ℝ}

theorem loss_nonneg (h : ℝ) (s : 0 ≤ t) : 0 ≤ loss h t := by
  unfold loss
  positivity

theorem cost_floor (p : 0 ≤ h) (s : 0 ≤ t) (x : ℝ) : 0.000002 ≤ cost h t x := by
  have E : 0 ≤ inc g h x := sub_nonneg.mpr (rising_g (sub_le_self x p))
  have C : 0 ≤ (1+t)*inc g h x := by positivity
  unfold cost
  linarith only [C,fee_nonneg p s x,loss_nonneg h s]

theorem within (p : 0 ≤ h) (s : 0 ≤ t) (t₁ : t ≤ 1) (x y : ℝ)
    (e : |y-x| ≤ (1+t)*h) :
    |g y - g x| ≤ cost h t x - 0.000002 := by
  obtain ⟨l,r⟩ := abs_le.mp e
  have J := fee_nonneg p s x
  have K := loss_nonneg h s
  rw [abs_le,cost]
  constructor
  · have H := retreat minor_reg lower_slope p s x
    have L := rising_g (show x-(1+t)*h ≤ y by linarith only [l])
    simp only [inc,minor] at H
    unfold inc loss
    linarith only [L,H,J]
  have H := advance major_reg upper_slope p (show 0 ≤ 1+t by linarith) x
  have U := rising_g (show y ≤ x+(1+t)*h by linarith only [r])
  simp only [inc,major] at H
  have A := stretch_G p s t₁ x
  unfold inc at A ⊢
  linarith only [A,H,U,K]

theorem smooth (p : 0 ≤ h) (s : 0 ≤ t) (t₁ : t ≤ 1) (x y : ℝ)
    (e : |y-x| ≤ (1+t)*h) (a : x ≤ 1) (b : y ≤ 1) :
    |seed.val y - seed.val x| ≤ cost h t x := by
  have H := abs_le.mp (within p s t₁ x y e)
  have L := abs_le.mp (uniform x a)
  have R := abs_le.mp (uniform y b)
  exact abs_le.mpr ⟨by linarith only [H.1,L.2,R.1],by linarith only [H.2,L.1,R.2]⟩

theorem over_one (p : 0 ≤ h) (s : 0 ≤ t) (x y : ℝ) :
    |seed.val y - seed.val x| ≤ cost h t x + 1.596 := by
  have A := global x
  have B := global y
  have C := cost_floor p s x
  exact abs_le.mpr ⟨by linarith only [A.2,B.1,C],by linarith only [A.1,B.2,C]⟩

end

end Ruler170.Enclose
#print axioms Ruler170.Enclose.smooth
