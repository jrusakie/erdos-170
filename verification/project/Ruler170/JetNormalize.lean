module

public import Ruler170.JetCell

/-!
# Turning a normalized polynomial into physical Taylor coefficients
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

def S : ℤ := 10^90

def translate (s : ℤ) : List ℤ → List ℤ
  | [] => []
  | c::t => comb c s 1 (translate s t)

theorem translate_ok (s : ℤ) (z : List ℤ) (x : ℝ) :
    eval (translate s z) x = eval z (s+x) := by
  induction z with
  | nil => rfl
  | cons c t ih => rw [translate,eval_comb,ih,eval,Int.cast_one,one_mul]

def quant (h r : ℤ) : List ℤ → ℕ → ℤ → ℤ → List ℤ
  | [],_,_,_ => []
  | c::t,k,n,d => (n*c/d) :: quant h r t (k+1) (n*h*(k+1)) (d*r)

theorem quant_error (h r : ℤ) (a : (0:ℝ) < r) (z : List ℤ) (k : ℕ) (n d : ℤ)
    (b : (0:ℝ) < d) {x : ℝ} (p : |x| ≤ 2) :
    |horner (quant h r z k n d) k x - ((n:ℝ)/d) * eval z ((h:ℝ)/r*x)| ≤ 4^z.length := by
  induction z generalizing k n d with
  | nil => simp [eval,quant,horner]
  | cons c t ih =>
    have V : (0:ℝ) < ((d*r:ℤ):ℝ) := by rw [Int.cast_mul]; exact mul_pos b a
    have H := ih (k+1) (n*h*(k+1)) (d*r) V
    have K := floor_cost (n*c) _ b
    have L := mul_le_mul p H (abs_nonneg _) (by norm_num)
    have C : ((n:ℝ)/d) * eval (c::t) ((h:ℝ)/r*x) =
        ((n*c:ℤ):ℝ)/d + x*((((n*h*(k+1):ℤ):ℝ)/((d*r:ℤ):ℝ))*eval t ((h:ℝ)/r*x))/((k:ℝ)+1) := by
      rw [eval]
      push_cast
      field_simp
    rw [quant,horner,C,List.length_cons,pow_succ,add_sub_add_comm]
    have w : 1 ≤ (4:ℝ)^t.length := one_le_pow₀ (by norm_num)
    apply (abs_add_le _ _).trans
    have D := (div_le_self (by positivity : 0 ≤ |x| * |horner
      (quant h r t (k+1) (n*h*(k+1)) (d*r)) (k+1) x -
      (((n*h*(k+1):ℤ):ℝ)/((d*r:ℤ):ℝ)) * eval t ((h:ℝ)/r*x)|)
      (by linarith : 1 ≤ (k:ℝ)+1)).trans L
    rw [← abs_mul,← abs_of_pos (by positivity : 0 < (k:ℝ)+1),
      ← abs_div,mul_sub,sub_div] at D
    exact (add_le_add K D).trans (by linarith only [w])

end

end Ruler170.Jets
#print axioms Ruler170.Jets.quant_error
