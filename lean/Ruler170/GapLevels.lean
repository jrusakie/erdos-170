module

public import Ruler170.GapPairTable

/-! Racionales usados para los valores a un lado de los dos extremos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

open Stationary Stationary.Solution Enclose

variable {a b : ℝ} {h w g : ℝ → ℝ} (S : Solution a b h w) (P : Variation a b h g)

def inverse : ℝ := 1.595912488647
def inverseSq : ℝ := 2.546936671418
def tip (β : ℝ) : ℝ := inverse - β*inverseSq
def beginX (β : ℝ) : ℝ := 0.161928485356 + β*5.895824831444

theorem yLevel : yData.val b₀ = -5.89582483144428002 := by
  have E : zeroValue yData = ((-589582483144428002:ℤ)*10^73:ℤ)/ (Jets.S : ℚ) :=
    Jets.zeroValue_eq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [Jets.level_value y_ok E]
  norm_num [Jets.S]

theorem wLevel : dual.val b₀ = 0.1619284853555056241377287210540511472729962054449711383 := by
  rw [Jets.level_value dual_ok Jets.vLevel_eq]
  norm_num [Jets.S,Jets.vLevel]

theorem begin_error {β : ℝ} (hb : |β| ≤ 1) :
    |w b - β*Yinside S P b - beginX β| ≤ 2e-12 := by
  have Y := response_at S P
  have W := dual_at S
  rw [yLevel,abs_le] at Y
  rw [wLevel,abs_le] at W
  have x : |Yinside S P b + 5.895824831444| ≤ 1e-12 := by
    rw [abs_le]
    constructor <;> linarith only [Y]
  have z := mul_le_mul hb x (abs_nonneg _) zero_le_one
  rw [← abs_mul,abs_le] at z
  rw [beginX,abs_le]
  constructor <;> linarith only [W,z]

include S

theorem inverse_error : |1/a - inverse| ≤ 1e-12 := by
  have h := S.atom_close
  rw [a₀,abs_le] at h
  rw [inverse,abs_le]
  rw [le_sub_iff_add_le,le_div_iff₀ S.1.atom_pos,sub_le_iff_le_add,div_le_iff₀ S.1.atom_pos]
  constructor <;> linarith only [h]

theorem square_error : |1/a^2 - inverseSq| ≤ 5e-12 := by
  have j := inverse_error S
  have i : |inverse| ≤ 1.6 := by norm_num [inverse]
  rw [show 1/a^2 = (1/a)*(1/a) by ring_nf]
  have h := Jets.simple i i j j
  rw [inverse,abs_le] at h
  rw [inverseSq,abs_le]
  constructor <;> linarith only [h]

theorem tip_error {β : ℝ} (hβ : |β| ≤ 1) :
    |1/a - β/a^2 - tip β| ≤ 6e-12 := by
  have h := mul_le_mul hβ (square_error S) (abs_nonneg _) zero_le_one
  rw [← abs_mul,abs_le] at h
  rw [tip,abs_le,div_eq_mul_inv β]
  simp only [one_div] at h
  constructor <;> linarith only [abs_le.mp (inverse_error S),h]

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.begin_error
#check @Gap.inverse_error
#check @Gap.square_error
#check @Gap.tip_error
#print axioms Gap.begin_error
#print axioms Gap.inverse_error
#print axioms Gap.square_error
#print axioms Gap.tip_error
