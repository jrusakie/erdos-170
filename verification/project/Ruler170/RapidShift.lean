module

public import Ruler170.RapidCharges
public import Ruler170.RapidTangent

/-! Lectura de la masa corregida con los datos del punto central.
El valor sólo entra por los enteros verificados en las dos desigualdades. -/

@[expose] public section
open Real MeasureTheory Set Filter
namespace Ruler170.Rapid
open Stationary Enclose Exact.Short PolynomialTrial Jets

def budget : ℚ := Exact.Short.start + (total dualData - aRef)

theorem table_sum : (budget:ℝ) = mass a₀ seed.val + ∫ x, dual.val x := by
  have E := sum_eq dualData (by decide +kernel)
  have V : (curve dualData).val = dual.val := by
    funext x
    simp only [Data.val,dual,Nat.cast_one,div_one]
  rw [V,mass] at E
  rw [budget,Rat.cast_add,Rat.cast_sub,initial,cast_a,E,add_sub_cancel_left]

theorem corrected_sum :
    corrected a₀ seed.val dual.val =
      (budget:ℝ) - (a₀*Stationary.pair dual.val seed.val + triple dual.val seed.val seed.val) := by
  have M := (v_piece.pair_int h_piece.integrable).const_mul a₀
  have T := v_piece.triple_int h_piece h_piece
  have E (t : ℝ) : slackD a₀ seed.val dual.val t =
      a₀ * (dual.val t * seed.val t) + dual.val t * corr seed.val seed.val t - dual.val t := by
    change dual.val t * (a₀*seed.val t+corr seed.val seed.val t-1) = _
    ring
  unfold corrected
  simp_rw [E]
  have W : Integrable (fun t ↦ a₀ * (dual.val t * seed.val t) +
      dual.val t * corr seed.val seed.val t) := M.add T
  rw [integral_sub W v_piece.integrable,integral_add M T,
    integral_const_mul,table_sum]
  unfold triple Stationary.pair
  ring

theorem shift_error {u v : Train} (a : massPair.test u = true) (b : massTriple.test v = true)
    {z : ℚ} (upper : boundQ (joint u v) ≤ budget - z + 6e-76)
    (lower : boundQ (Jets.scale (-1) (joint u v)) ≤ -(budget - z) + 6e-76) :
    |(z:ℝ)-answer| ≤ 4.14e-75 := by
  have C := trial_close
  have D := both_bids a b upper lower
  rw [Rat.cast_sub] at D
  rw [corrected_sum] at C
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp C,abs_le.mp D]

end Ruler170.Rapid
#print axioms Ruler170.Rapid.shift_error
