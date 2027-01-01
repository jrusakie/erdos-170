module

public import Ruler170.JetBinomial

/-!
# Enclosing a whole polynomial from its Bernstein coefficients
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

open Finset

def coeffs (h : ℝ) : List ℤ → ℕ → ℕ → ℕ → ℝ
  | [],_,_,_ => 0
  | a::p,k,n,j => (a:ℝ) + (h / ((k:ℝ)+1)) * j * coeffs h p (k+1) (n-1) (j-1) / n

theorem reproduce (h x : ℝ) (p : List ℤ) (k n : ℕ) (u : p.length ≤ n) :
    mean n x (coeffs h p k n) = horner p k (h*x) := by
  induction p generalizing n k with
  | nil => exact mean_constant n x 0
  | cons a p ih =>
    cases n with
    | zero => simp at u
    | succ n =>
      have e : coeffs h (a::p) k (n+1) =
          fun j ↦ (a:ℝ) + (h/((k:ℝ)+1)) * j * coeffs h p (k+1) n (j-1) / ((n:ℝ)+1) := by
        funext j
        rw [coeffs,Nat.cast_succ,Nat.add_sub_cancel]
      rw [e,mean_step,ih _ _ (by simpa using u),horner]
      ring

theorem in_range {n : ℕ} (f : ℕ → ℝ) {x b : ℝ} (p : x ∈ Icc (0:ℝ) 1)
    (h : ∀ i ≤ n, |f i| ≤ b) : |mean n x f| ≤ b := by
  calc
    _ ≤ ∑ j ∈ range (n+1), |wt n x j * f j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (n+1), wt n x j * b := by
      refine sum_le_sum fun i hi ↦ ?_
      have A : 0 ≤ wt n x i := by
        have a := p.1
        have c := sub_nonneg.mpr p.2
        unfold wt
        positivity
      rw [abs_mul,abs_of_nonneg A]
      exact mul_le_mul_of_nonneg_left (h _ (Nat.le_of_lt_succ (mem_range.mp hi))) A
    _ = _ := mean_constant _ _ _

theorem enclosure {h x b : ℝ} (p : List ℤ) (e : x ∈ Icc (0:ℝ) h)
    (H : ∀ i ≤ p.length, |coeffs h p 0 p.length i| ≤ b) : |E p x| ≤ b := by
  obtain ⟨z,hz,rfl⟩ : ∃ z ∈ Icc (0:ℝ) 1, x = h*z := by
    rcases (show 0 ≤ h from e.1.trans e.2).eq_or_lt with rfl|a
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [mul_zero]; exact le_antisymm e.2 e.1⟩
    exact ⟨x/h,⟨div_nonneg e.1 a.le,(div_le_one a).mpr e.2⟩,(mul_div_cancel₀ _ a.ne').symm⟩
  rw [E_eq,← reproduce h z p 0 p.length le_rfl]
  exact in_range _ hz H

end

end Ruler170.Jets
#print axioms Ruler170.Jets.enclosure
