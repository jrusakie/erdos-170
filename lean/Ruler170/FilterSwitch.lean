module

public import Ruler170.FilterRoots

/-! Integral absoluta mediante las primitivas en cortes racionales, con error acumulado independiente de la partición. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

def ordered : ℤ → List ℤ → Bool
  | i,[] => decide (i ≤ radixX)
  | i,j::p => decide (i ≤ j) && ordered j p

theorem ordered.le {i : ℤ} {p : List ℤ} (h : ordered i p = true) : i ≤ radixX := by
  induction p generalizing i with
  | nil => exact of_decide_eq_true h
  | cons j p ih =>
    rw [ordered,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.trans (ih h.2)

theorem chain_nn {p : List ℤ} {i : ℤ} {x : ℝ} (h : ordered i p = true)
    (u : x ≤ grid i) : 0 ≤ chain p x := by
  induction p generalizing i with
  | nil => rw [chain];norm_num
  | cons j p ih =>
    rw [ordered,Bool.and_eq_true,decide_eq_true_eq] at h
    have H := u.trans (grid_mono h.1)
    rw [chain]
    refine mul_nonneg (sub_nonneg.mpr ?_) (ih h.2 H)
    rw [mul_comm]
    exact (le_div_iff₀ radix_pos).mp H

theorem fits_neg {p : List ℤ} {j : ℤ} {x y : ℝ}
    (h : fits (j::p) x y) (l : grid j ≤ x) : fits p x (-y) := by
  obtain ⟨v,u,g⟩ := h
  have K : (j:ℝ) ≤ radixX*x := by rw [mul_comm];exact (div_le_iff₀ radix_pos).mp l
  refine ⟨v*(radixX*x-j),mul_nonneg u (sub_nonneg.mpr K),?_⟩
  rw [chain] at g
  rw [show -y-v*(radixX*x-j)*chain p x = -(y-v*((j-radixX*x)*chain p x)) by ring,abs_neg]
  exact g

theorem first_piece {a b : ℝ} {f : ℝ → ℝ} {p : List ℤ}
    (h : a ≤ b) (c : Continuous f)
    (e : ∀ x ∈ Icc a b, fits p x (f x)) (z : ∀ x ∈ Icc a b, 0 ≤ chain p x) :
    (∫ x in a..b, |f x|) ≤ (∫ x in a..b, f x) + (b-a)*(2*toll) := by
  have v : Continuous (fun x ↦ f x + 2*toll) := c.add continuous_const
  have g : (∫ x in a..b, |f x|) ≤ ∫ x in a..b, (f x + 2*toll) := by
    refine intervalIntegral.integral_mono_on h (c.abs.intervalIntegrable _ _)
      (v.intervalIntegrable _ _) fun x hx ↦ ?_
    obtain ⟨w,o,r⟩ := e x hx
    have T : 0 ≤ toll := by unfold toll;norm_num
    rw [abs_le]
    constructor <;> linarith only [T,(abs_le.mp r).1,mul_nonneg o (z x hx)]
  rwa [intervalIntegral.integral_add (c.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul] at g

def alternating (F : ℤ → ℝ) : ℤ → List ℤ → ℝ
  | i,[] => F radixX - F i
  | i,j::p => F j-F i-alternating F j p

theorem alternating_neg (F : ℤ → ℝ) (i : ℤ) (p : List ℤ) :
    alternating (fun t ↦ -F t) i p = -alternating F i p := by
  induction p generalizing i with
  | nil => rw [alternating,alternating]; ring
  | cons j p ih => rw [alternating,alternating,ih];ring

theorem absolute_bound {f : ℝ → ℝ} (c : Continuous f)
    {F : ℤ → ℝ} (r : ∀ a b, (∫ x in grid a..grid b, f x) = F b - F a)
    {i : ℤ} {p : List ℤ} (h : ordered i p = true)
    (e : ∀ x ∈ Icc (grid i) (grid radixX), fits p x (f x)) :
    (∫ x in grid i..grid radixX, |f x|) ≤ alternating F i p + (grid radixX-grid i)*(2*toll) := by
  induction p generalizing f F i with
  | nil =>
    rw [alternating,← r]
    exact first_piece (grid_mono (ordered.le h)) c e (fun _ _ ↦ by rw [chain]; norm_num)
  | cons j p ih =>
    rw [ordered,Bool.and_eq_true,decide_eq_true_eq] at h
    have a := grid_mono h.1
    have b := grid_mono (ordered.le h.2)
    have H := first_piece (p:=j::p) a c (fun x u ↦ e x ⟨u.1,u.2.trans b⟩)
      (fun x u ↦ chain_nn (i:=j) (by rw [ordered,decide_eq_true (le_refl _),h.2]; rfl) u.2)
    have R (u v : ℤ) : (∫ x in grid u..grid v, -f x) = -F v - -F u := by
      rw [intervalIntegral.integral_neg,r];ring
    have K := ih (f:=fun x ↦ -f x) (F:=fun u ↦ -F u) c.neg R h.2
      (fun x u ↦ fits_neg (e x ⟨a.trans u.1,u.2⟩) u.1)
    simp only [abs_neg,alternating_neg] at K
    rw [r] at H
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (c.abs.intervalIntegrable (grid i) (grid j)) (c.abs.intervalIntegrable _ _),alternating]
    linarith only [H,K]

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.absolute_bound
#print axioms Ruler170.FinitePoly.absolute_bound
