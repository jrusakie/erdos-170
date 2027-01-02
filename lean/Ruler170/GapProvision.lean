module

public import Ruler170.GapLongFloor

/-! La distancia al salto decide qué mayorante cuadrático usar. -/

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

/-- La cifra en el umbral cuenta también para átomos. -/
def crossPrice (x : ℝ) := 0.10085 + 1.18*x + 3.75*x^2

structure Provision (ρ a c : ℝ) : Prop where
  offset : 0 ≤ a
  slope : 0 ≤ c
  cover : ∀ y, ρ ≤ y → crossPrice (y-ρ) ≤ a + c*y^2
  fits : 81/128 * (a + c*0.00023944) ≤ room ρ

theorem near_room {ρ : ℝ} (h : ρ ∈ Icc (0:ℝ) 0.015474) :
    Provision ρ (0.10085 - 1.18*ρ + 1.18*0.015474/2 - 3.75*ρ^2)
      (1.18/(2*0.015474)+3.75) := by
  refine ⟨?_,by norm_num,?_,?_⟩
  · linarith only [h.2,pow_le_pow_left₀ h.1 h.2 2]
  · intro y hy
    unfold crossPrice
    linarith only [sq_nonneg (y-0.015474),mul_nonneg h.1 (sub_nonneg.mpr hy)]
  · unfold room
    linarith only [h.2,sq_nonneg (ρ-0.015474)]

theorem far_room_cost {ρ : ℝ} (h : ρ ∈ Icc (0.015474:ℝ) 0.1102) :
    81/128 * (0.10085*0.00023944) ≤ ρ^2*room ρ := by
  have a : 0 ≤ ρ-0.015474 := sub_nonneg.mpr h.1
  have b : 0 ≤ 0.1102-ρ := sub_nonneg.mpr h.2
  unfold room
  linarith only [pow_nonneg a 4,mul_nonneg (pow_nonneg a 3) b,
    mul_nonneg (sq_nonneg (ρ-0.015474)) (sq_nonneg (0.1102-ρ)),
    mul_nonneg a (pow_nonneg b 3),pow_nonneg b 4]

theorem far_room {ρ : ℝ} (h : ρ ∈ Icc (0.015474:ℝ) 0.1102) :
    Provision ρ 0 (0.10085/ρ^2) := by
  have r : 0 < ρ := lt_of_lt_of_le (by norm_num) h.1
  have p := sq_pos_of_pos r
  refine ⟨le_rfl,by positivity,?_,?_⟩
  · intro y hy
    have e : 0 ≤ 0.2017-1.18*ρ := by linarith only [h.2]
    have f : 0 ≤ 0.10085-3.75*ρ^2 := by linarith only [pow_le_pow_left₀ r.le h.2 2]
    rw [zero_add,div_mul_eq_mul_div,le_div_iff₀ p]
    unfold crossPrice
    linarith only [mul_nonneg (mul_nonneg r.le e) (sub_nonneg.mpr hy),
      mul_nonneg f (sq_nonneg (y-ρ))]
  rw [zero_add,div_mul_eq_mul_div (0.10085:ℝ),← mul_div_assoc,div_le_iff₀ p]
  linarith only [far_room_cost h]

theorem provision {ρ : ℝ} (h : ρ ∈ Icc (0:ℝ) 0.1102) :
    ∃ a c, Provision ρ a c := by
  rcases le_total ρ 0.015474 with l|l
  · exact ⟨_,_,near_room ⟨h.1,l⟩⟩
  exact ⟨_,_,far_room ⟨l,h.2⟩⟩

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.near_room
#check @Gap.far_room
#check @Gap.provision
#print axioms Gap.near_room
#print axioms Gap.far_room
#print axioms Gap.provision
