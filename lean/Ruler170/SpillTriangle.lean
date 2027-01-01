module

public import Ruler170.SpillEdges

/-! Suma de radios admisibles para los tres cuadrados del precio. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes

theorem price_scale (s : Share) (A : Axes) (a : ℝ) (F : Signals) :
    s.price A (a • F) = a^2*s.price A F := by
  rw [Share.price,Share.price,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ s.cost_scale A _ _

theorem price_normalize {s : Share} {A : Axes} {F : Signals} {a : ℝ}
    (p : 0 < a) (h : s.price A F ≤ a^2) : s.price A (a⁻¹ • F) ≤ 1 := by
  rw [price_scale]
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq
  rw [← mul_pow,inv_mul_cancel₀ p.ne',one_pow]

theorem price_sum {s : Share} {A : Axes} {F G : Signals}
    (u : Shares.Valid F) (v : Shares.Valid G) {a b : ℝ} (p : 0 < a) (q : 0 < b)
    (h : s.price A F ≤ a^2) (e : s.price A G ≤ b^2) :
    s.price A (F+G) ≤ (a+b)^2 := by
  let x := b/(a+b)
  have m : x ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold x; positivity,(div_le_one (by positivity)).mpr (by linarith only [p])⟩
  have U : Shares.Valid (a⁻¹ • F) := fun i ↦ scaled _ (u i)
  have V : Shares.Valid (b⁻¹ • G) := fun i ↦ scaled _ (v i)
  have E := blend_price m U V s A (price_normalize p h) (price_normalize q e)
  have eq : F + G = (a+b) • blend x (a⁻¹ • F) (b⁻¹ • G) := by
    funext i t
    simp only [blend,x,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring
  rw [eq,price_scale]
  exact (mul_le_mul_of_nonneg_left E (sq_nonneg _)).trans_eq (mul_one _)

theorem gap_payment {F : Signals} (h : Shares.Valid F) :
    Shares.gap.price chosen F ≤ 25*Shares.power F := by
  rw [Share.price,Shares.power,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have E := Shares.gap.cost_trial chosen (by norm_num [Shares.gap]) (by norm_num [Shares.gap])
    (h i) 0 0
  apply E.trans_eq
  norm_num [Shares.gap]
  ring

theorem gap_increment {F G : Signals} (u : Shares.Valid F) (v : Shares.Valid G)
    {a b : ℝ} (p : 0 < a) (q : 0 < b) (h : Shares.gap.price chosen F ≤ a^2)
    (e : Shares.power G ≤ (b/5)^2) :
    Shares.gap.price chosen (F+G) ≤ (a+b)^2 := by
  refine price_sum u v p q h ((gap_payment v).trans ?_)
  linarith only [e]

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @price_sum
#check @gap_payment
#check @gap_increment
#print axioms price_sum
#print axioms gap_payment
#print axioms gap_increment
