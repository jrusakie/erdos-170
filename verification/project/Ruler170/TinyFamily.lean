module

public import Ruler170.TinyFlat
public import Ruler170.LegModerate

/-! Cobertura de toda varianza positiva y existencia de los filtros antes del frente. -/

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

variable {L : ℝ} (h : 358 ≤ L)
include h

theorem raw_tail : Tail (raw L) (0.055/L) 1 (0.95*(0.055/L)^2) := by
  intro t u
  have P : 0 < L := by linarith
  have A := (first_wave h u).trans (show 0.21/L^2 ≤ 0.001/L by field_simp;linarith)
  have B := flat_wave h u
  simp only [Fin.sum_univ_two,raw,ite_true,one_ne_zero,ite_false,
    show 2*(0.055/L) = rate L by rw [rate];ring]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) A 2) (pow_le_pow_left₀ (norm_nonneg _) B 2))
    (gate_high _ _) (gate_low (by norm_num) u.le) (by positivity)) (by norm_num)).trans ?_
  field_simp
  norm_num

theorem pair_tail : Tail (pair L) (0.055/L) 1 (0.95*(0.055/L)^2) :=
  reduce_tail (normalizer_range h).1 (normalizer_range h).2 (raw_tail h) (by positivity)

theorem at_scale {v : ℝ} (e : v = 0.95*(0.055/L)^2) (u : v ≤ Assembly.cut 358) :
    ∃ n : Pair, Row n v := by
  have P : 0 < L := by linarith
  refine ⟨_,(pair_slab h).row (by positivity : 0 < 0.055/L) le_rfl (by rw [div_one,e])
    ?_ (pair_signs h) ?_⟩
  · rw [ite_eq_left (show Reserve.short v from u)]
  rw [e]
  exact pair_tail h

omit h

theorem tiny_rows : SmallFamily := by
  intro v i
  have p := dilate_pos (by norm_num : (0:ℝ) < 1) i.1
  have d : dilate 1 v ≤ 0.055/358 := by
    apply dilate_le (by norm_num) (by norm_num)
    simpa only [one_pow,one_mul,Assembly.cut] using i.2.le
  let L := 0.055 / dilate 1 v
  have A : 358 ≤ L := by
    rw [show L = 0.055/dilate 1 v from rfl,le_div_iff₀ p]
    linarith only [d]
  have E : 0.055/L = dilate 1 v := by unfold L;field_simp
  apply at_scale A _ i.2.le
  rw [E]
  simpa only [div_one] using dilate_eq (by norm_num : (0:ℝ) < 1) i.1.le

theorem all_rows : Family := combine tiny_rows

theorem all_filters : Reserve.Filters := filters all_rows

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.pair_tail
#check @Ruler170.FinitePoly.Tiny.tiny_rows
#check @Ruler170.FinitePoly.Tiny.all_rows
#check @Ruler170.FinitePoly.Tiny.all_filters
#print axioms Ruler170.FinitePoly.Tiny.pair_tail
#print axioms Ruler170.FinitePoly.Tiny.tiny_rows
#print axioms Ruler170.FinitePoly.Tiny.all_rows
#print axioms Ruler170.FinitePoly.Tiny.all_filters
