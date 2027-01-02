module

public import Ruler170.JetGather

/-!
# One-sided integer division and errors in the nearest translates
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

theorem floor_cost (m n : ℤ) (p : (0:ℝ) < n) :
    |((m/n:ℤ):ℝ) - (m:ℝ)/n| ≤ 1 := by
  have E : 0 < n := by exact_mod_cast p
  have L : (0:ℝ) ≤ ((m%n:ℤ):ℝ) := by exact_mod_cast Int.emod_nonneg m E.ne'
  have U : ((m%n:ℤ):ℝ) < (n:ℝ) := by exact_mod_cast Int.emod_lt_of_pos m E
  have C : ((m%n:ℤ):ℝ) + n*((m/n:ℤ):ℝ) = m := by exact_mod_cast Int.emod_add_mul_ediv m n
  apply (mul_le_mul_iff_left₀ p).mp
  rw [← abs_of_pos p,← abs_mul,abs_of_pos p,sub_mul,div_mul_cancel₀ _ p.ne']
  exact abs_le.mpr ⟨by linarith only [C,U],by linarith only [C,L,p]⟩

def compute (h : ℕ) : List ℤ → ℕ → ℤ
  | [],_ => 0
  | a::p,k => a + ((h:ℤ)*compute h p (k+1)) / ((B:ℤ)*(k+1))

def move (h : ℕ) : List ℤ → List ℤ
  | [] => []
  | a::p => compute h (a::p) 0 :: move h p

theorem floor_one (a : ℤ) (h k : ℕ) :
    |(((h:ℤ)*a/((B:ℤ)*(k+1)):ℤ):ℝ) - edge h*a/((k:ℝ)+1)| ≤ 1 := by
  have P : (0:ℝ) < ((B*(k+1):ℤ):ℝ) := by
    have := base_pos
    push_cast
    positivity
  have e := floor_cost ((h:ℤ)*a) _ P
  rw [Int.cast_mul (B:ℤ),Int.cast_mul (h:ℤ),Int.cast_add,Int.cast_one,
    Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,div_mul_eq_div_div] at e
  rw [edge,div_mul_eq_mul_div]
  exact e

theorem compute_error {h : ℕ} (a : edge h ≤ 2) (p : List ℤ) (i : ℕ) :
    |(compute h p i:ℝ) - horner p i (edge h)| ≤ 4^p.length := by
  induction p generalizing i with
  | nil => simp [compute,horner]
  | cons c p ih =>
    rw [compute,horner,Int.cast_add,add_sub_add_left_eq_sub,List.length_cons,pow_succ]
    have K := floor_one (compute h p (i+1)) h i
    have b : 0 ≤ edge h := by unfold edge; positivity
    refine (abs_sub_le _ (edge h * (compute h p (i+1):ℝ) / ((i:ℝ)+1)) _).trans ?_
    refine le_trans (b:=1+2*4^p.length) (add_le_add K ?_) ?_
    swap
    ·
      have r : 1 ≤ (4:ℝ)^p.length := one_le_pow₀ (by norm_num)
      linarith only [r]
    rw [← sub_div,← mul_sub,abs_div,abs_of_pos (by positivity : 0 < (i:ℝ)+1),
      abs_mul,abs_of_nonneg b]
    exact (div_le_self (by positivity) (by linarith)).trans
      (mul_le_mul a (ih _) (abs_nonneg _) (by norm_num))

end

end Ruler170.Jets
#print axioms Ruler170.Jets.compute_error
