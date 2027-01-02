module

public import Ruler170.JetWeight

/-! Una unidad de error al tomar la parte entera de cada coeficiente.
Se aprovecha el divisor k+1 de la base de potencias divididas. -/

@[expose] public section
open Real MeasureTheory Set Filter
namespace Ruler170.Jets.Sharp
open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary

noncomputable section

def bill (k : ℕ) : ℝ := if k = 0 then 9 else if k = 1 then 4 else 3

theorem paid (k : ℕ) : 0 ≤ bill k := by
  unfold bill
  split_ifs <;> norm_num

theorem bill_step (k : ℕ) : 1 + 2 * bill (k+1) / ((k:ℝ)+1) ≤ bill k := by
  rcases k with _|k
  · norm_num [bill]
  rcases k with _|k
  · norm_num [bill]
  have F : bill (k+2) = 3 := by simp [bill]
  have G : bill (k+2+1) = 3 := by simp [bill]
  rw [F,G]
  push_cast
  have K : (0:ℝ) ≤ k := by positivity
  have H : (2:ℝ)*3 / ((k:ℝ)+1+1+1) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [K]
  linarith only [H]

theorem quant_fine (h r : ℤ) (a : (0:ℝ) < r) (z : List ℤ) (k : ℕ) (n d : ℤ)
    (b : (0:ℝ) < d) {x : ℝ} (p : |x| ≤ 2) :
    |horner (quant h r z k n d) k x - ((n:ℝ)/d) * eval z ((h:ℝ)/r*x)| ≤ bill k := by
  induction z generalizing k n d with
  | nil => simpa only [eval,quant,horner,mul_zero,sub_zero,abs_zero] using paid k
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
    rw [quant,horner,C,add_sub_add_comm]
    apply (abs_add_le _ _).trans
    apply le_trans _ (bill_step k)
    apply add_le_add K
    rw [← sub_div,← mul_sub,abs_div,abs_of_pos (by positivity : 0 < (k:ℝ)+1),abs_mul]
    exact div_le_div_of_nonneg_right L (by positivity)

end
end Ruler170.Jets.Sharp
#print axioms Ruler170.Jets.Sharp.quant_fine
