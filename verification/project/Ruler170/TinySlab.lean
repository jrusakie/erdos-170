module

public import Ruler170.TinyContact

/-! Todos los datos geométricos de la franja pequeña tras la normalización. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Ruler170.Affine.Spill
open Filter
open scoped Topology
open Strip
namespace Tiny

def normalizer (L : ℝ) := (√(squareMass (raw L)))⁻¹
def pair (L : ℝ) := reduce (normalizer L) (raw L)

variable {L : ℝ} (h : 358 ≤ L)
include h

theorem normalizer_range : 0 ≤ normalizer L ∧ normalizer L ≤ 1 := by
  have K : 1 ≤ √(squareMass (raw L)) := by
    rw [Real.le_sqrt (by norm_num) (le_trans zero_le_one (raw_enough h)),one_pow]
    exact raw_enough h
  exact ⟨inv_nonneg.mpr (sqrt_nonneg _),inv_le_one_of_one_le₀ K⟩

theorem pair_norm : squareMass (pair L) = 1 := by
  have P := lt_of_lt_of_le zero_lt_one (raw_enough h)
  rw [pair,reduce_norm,normalizer,inv_pow,sq_sqrt P.le,inv_mul_cancel₀ P.ne']

theorem pair_signs : Signs (pair L) (4*(0.055/L)) L := by
  rw [show 4*(0.055/L) = tilt L by unfold tilt;ring]
  exact reduce_signs (raw_signs h) _

theorem pair_slab : Slab (pair L) L 1 (0.055/L) 12.2 := by
  have P : 0 < L := by linarith
  obtain ⟨a,b⟩ := normalizer_range h
  refine ⟨reduce_support (raw_support L) _,pair_norm h,P.le,?_,by norm_num,?_,?_,
    small_rates h a b,0,0.125,0.13,le_rfl,by norm_num,by norm_num,?_,?_,?_,?_⟩
  · rw [mul_div_cancel₀ _ P.ne']
  · rw [pair,one_pow,one_mul,reduce_spread]
    exact reduce_le a b (raw_spread h) (by norm_num)
  · rw [pair,one_pow,one_mul,reduce_fourth]
    refine (mul_le_mul_of_nonneg_left (reduce_le a b (raw_fourth h) (by positivity))
      (sq_nonneg _)).trans ?_
    field_simp
    norm_num
  · rw [pair,reduce_kernel]
    exact reduce_le a b (raw_height h) (by norm_num)
  · intro z i
    rw [pair,reduce_kernel,reduce_kernel,← mul_sub]
    have := i.1
    exact reduce_le a b (raw_contact h z i) (by positivity)
  · field_simp
    linarith only [h]
  field_simp
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 358) h 3]

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.normalizer_range
#check @Ruler170.FinitePoly.Tiny.pair_norm
#check @Ruler170.FinitePoly.Tiny.pair_signs
#check @Ruler170.FinitePoly.Tiny.pair_slab
#print axioms Ruler170.FinitePoly.Tiny.normalizer_range
#print axioms Ruler170.FinitePoly.Tiny.pair_norm
#print axioms Ruler170.FinitePoly.Tiny.pair_signs
#print axioms Ruler170.FinitePoly.Tiny.pair_slab
