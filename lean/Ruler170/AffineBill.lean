module

public import Ruler170.AffineExtended

/-! Pago conjunto de los tres coeficientes afines para la comparación de masas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

/-- El precio puede calcularse directamente o por suma de cotas parciales. -/
inductive Charge {k : Tilt} (p : Profiles k) (b : ℝ) : X → ℝ → Prop where
  | basic {m : X} {c : ℝ} (n : 0 ≤ c) (h : Bounded p b m c) : Charge p b m c
  | plus {m n : X} {c d : ℝ} (hm : Charge p b m c) (hn : Charge p b n d) :
      Charge p b (m+n) (c+d)
  | mul (t : ℝ) {m : X} {c : ℝ} (hm : Charge p b m c) : Charge p b (t • m) (|t| * c)

variable {k : Tilt} {p : Profiles k} {s : Setting} {w : Corners s}

theorem Charge.bound (d : Localization.Core s.a s.b s.μ) (w : Corners s)
    {m : X} {c : ℝ} (h : Charge p s.b m c) :
    |read (residual s) m| ≤ c * √(s.energy k) := by
  induction h with
  | basic n h => exact Bounded.bound_core d w n h
  | plus _ _ h₁ h₂ =>
    rw [add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
  | mul t _ h =>
    rw [scale,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

def Front.linear (u : Front) (k : Tilt) : X := u.main k + u.ell k + u.β^2 • u.force k

/-- Se usa el hueco del frente concreto, sin reemplazarlo por el peor caso. -/
def Front.budget (u : Front) := 0.021008 - u.γ

theorem Domain.budget {B : Source} {u : Front} (d : Domain B u) : 0.016592 ≤ u.budget := by
  unfold Front.budget
  linarith only [d.gap.2]

def Bill (u : Front) {k : Tilt} (p : Profiles k) (leak : ℝ) :=
  ∃ (m : X) (c : ℝ), Charge p u.b m c ∧
    Lower u.shape u.A (u.linear k - m)
      (5.70 * fee u.V * u.V + leak + c^2/(4*u.budget) - u.constant k)

theorem square_price {a q : ℝ} (ha : 0 < a) (n : 0 ≤ q) (c : ℝ) :
    c * √q ≤ a*q + c^2/(4*a) := by
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  have t := sq_nonneg (c-2*a*√q)
  rw [sub_sq,mul_pow,Real.sq_sqrt n] at t
  linarith only [t]

theorem Bill.covers {leak : ℝ} (d : Localization.Core s.a s.b s.μ)
    (h : Bill (front s w) p leak) :
    let u := s.tests_core d k w
    5.70*s.fee*s.V + leak ≤ u.core + u.terms.ell + s.β^2*u.force +
      (0.021008-s.γ)*s.energy k := by
  obtain ⟨m,c,hc,hL⟩ := h
  have B : 0 < 0.021008 - s.γ := by
    have hh : s.γ ≤ 0.004416 := d.gap_hi
    linarith only [hh]
  have F : 5.70*s.fee*s.V + leak + c^2/(4*(0.021008-s.γ)) - (front s w).constant k ≤
      read (residual s) ((front s w).linear k - m) := Lower.bound (s := s) hL
  have H := (abs_le.mp (Charge.bound (p := p) d w hc)).1
  have E := square_price B (s.norm_nonneg k) c
  rw [minus,Front.linear,add,add,scale,ell_eq_core s d k w,force_eq_core s d k w,
    show (front s w).β = s.β from rfl] at F
  dsimp only
  linarith only [F,H,E,core_eq_core s d k w]

end Ruler170.Affine
open Ruler170.Affine
#check @Charge.bound
#print Bill
#check @Bill.covers
#print axioms Charge.bound
#print axioms Bill.covers
