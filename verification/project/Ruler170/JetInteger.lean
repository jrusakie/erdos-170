module

public import Ruler170.JetBernstein

/-!
# Directed rounding of the Bernstein recursion
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

def coeffZ (h : ℕ) : List ℤ → ℕ → ℕ → ℕ → ℤ
  | [],_,_,_ => 0
  | a::p,k,n,j =>
    if j = 0 then a else
      a + ((h:ℤ)*j*coeffZ h p (k+1) (n-1) (j-1)) / ((B:ℤ)*(k+1)*n)

def multiplier (h k n j : ℕ) := edge h / ((k:ℝ)+1) * j / n

theorem floor_B (a : ℤ) (h k n j : ℕ) (u : 0 < n) :
    |(((h:ℤ)*j*a/((B:ℤ)*(k+1)*n):ℤ):ℝ) - multiplier h k n j*a| ≤ 1 := by
  have P : (0:ℝ) < ((B*(k+1)*n:ℤ):ℝ) := by
    have := base_pos
    push_cast
    positivity
  have e := floor_cost ((h:ℤ)*j*a) _ P
  have E : (((h:ℤ)*j*a:ℤ):ℝ) / (((B:ℤ)*(k+1)*n:ℤ):ℝ) =
      multiplier h k n j * a := by
    push_cast [multiplier,edge]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rwa [← E]

theorem multiplier_range {h n j : ℕ} (a : edge h ≤ 2) (p : j ≤ n) (k : ℕ) :
    0 ≤ multiplier h k n j ∧ multiplier h k n j ≤ 2 := by
  have P : 0 ≤ edge h := by unfold edge; positivity
  unfold multiplier
  refine ⟨by positivity,?_⟩
  rw [mul_div_assoc]
  have q : (j:ℝ)/n ≤ 1 := by
    by_cases c : 0 < n
    · exact (div_le_one (by positivity)).mpr (by exact_mod_cast p)
    have : n = 0 := by omega
    simp [this]
  exact (mul_le_mul ((div_le_self P (by linarith)).trans a) q
    (by positivity) (by norm_num)).trans (by norm_num)

theorem coeff_error {h : ℕ} (a : edge h ≤ 2) (p : List ℤ)
    (k n j : ℕ) (v : j ≤ n) :
    |(coeffZ h p k n j:ℝ) - coeffs (edge h) p k n j| ≤ 4^p.length := by
  induction p generalizing k n j with
  | nil => simp [coeffZ,coeffs]
  | cons c p ih =>
    rw [coeffZ,coeffs,List.length_cons,pow_succ]
    have r : 1 ≤ (4:ℝ)^p.length := one_le_pow₀ (by norm_num)
    split
    · next j₀ => simp [j₀]
    next j₀ =>
    rw [Int.cast_add,add_sub_add_left_eq_sub,mul_div_right_comm _ _ (n:ℝ)]
    have V := multiplier_range a v k
    have H := floor_B (coeffZ h p (k+1) (n-1) (j-1)) h k n j (by omega)
    have T := ih (k+1) (n-1) (j-1) (by omega)
    have Z := mul_le_mul V.2 T (abs_nonneg _) (by norm_num)
    rw [← abs_of_nonneg V.1,← abs_mul,mul_sub] at Z
    exact (abs_sub_le _ _ _).trans ((add_le_add H Z).trans (by linarith only [r]))

end

end Ruler170.Jets
#print axioms Ruler170.Jets.coeff_error
