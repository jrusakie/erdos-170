module

public import Ruler170.StripSeries

/-! Precisión uniforme del momento oscilante sobre toda la zona compacta. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter Finset
open scoped Topology
namespace Strip

def calibrated (p : Panel) (Z j k : ℕ) (u : List ℤ) :=
  check p Z j k 0 u &&
    decide (u.length ≤ 200 ∧ Z ≤ 2*u.length+1 ∧
      Z^(2*u.length+j)*10^10 ≤ (2*u.length+j).factorial)

def realGrid (u : List ℤ) (t : ℝ) := eval u t / (grid64:ℝ)

theorem tail_term {n Z j : ℕ} (u : Z^(2*n+j)*10^10 ≤ (2*n+j).factorial)
    {x : ℝ} (l : 0 ≤ x) (h : x ≤ Z) : term j x n ≤ 1e-10 := by
  have B : (Z:ℝ)^(2*n+j)*10^10 ≤ ((2*n+j).factorial:ℝ) := by exact_mod_cast u
  have F : 0 < ((2*n+j).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [term,div_le_iff₀ F]
  linarith only [B,pow_le_pow_left₀ l h (2*n+j)]

theorem precision {p : Panel} (s : p.Sound) (b : p.modulus 0 ≤ 1.1)
    {Z j k : ℕ} (a : j ≤ 1) {u : List ℤ} (h : calibrated p Z j k u = true)
    {y : ℝ} (g : y ∈ Set.Icc (0:ℝ) 1) :
    |tone p j k (Z*y) - y^j * realGrid u (y^2)| ≤ 2e-10 := by
  simp only [calibrated,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨H,d,q,t⟩ := h
  have l := g.1
  have m : (Z:ℝ)*y ≤ Z := mul_le_of_le_one_right (Nat.cast_nonneg _) g.2
  have J : (Z:ℝ) ≤ 2*u.length+1 := by exact_mod_cast q
  have K : 0 ≤ (Z:ℝ)*y := by positivity
  have e := (poly_error p a k K (m.trans J)).trans
    (mul_le_mul b (tail_term t K m) (by unfold term; positivity) (by norm_num))
  rw [series_eq] at e
  have r := check_le s H (t:=y^2) ⟨sq_nonneg _,pow_le_one₀ l g.2⟩
  have P : |y^j*seriesAt p Z j k 0 u.length (y^2)-y^j*realGrid u (y^2)| ≤ 1e-11 := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg l j)]
    apply (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ l g.2)).trans
    refine r.trans ((div_le_iff₀ grid_pos).mpr ?_)
    exact (show (u.length:ℝ) ≤ 200 by exact_mod_cast d).trans (by norm_num [grid64])
  apply (abs_sub_le _ (y^j*seriesAt p Z j k 0 u.length (y^2)) _).trans
  linarith only [e,P]

end Strip

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Strip.tail_term
#check @Ruler170.FinitePoly.Strip.precision
#print axioms Ruler170.FinitePoly.Strip.tail_term
#print axioms Ruler170.FinitePoly.Strip.precision
