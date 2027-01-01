module

public import Ruler170.TraceOutside

/-!
# A uniform row majorant including both moving lines
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Trace
open Ruler170.Stationary (b₀)

namespace Errors
variable {A : Plan} {c : Recipe} {a r x y : ℝ} (e : Errors A c r) (t : Near c.b)

theorem large_line (h : ¬ Off (x-y)) :
    1 ≤ Pair.flag (x+b₀) y + Pair.flag (x-b₀) y := by
  have E : |x-y| ∈ Pair.window b₀ := not_not.mp h
  rcases le_total x y with p|p
  · rw [abs_of_nonpos (sub_nonpos.mpr p)] at E
    have H : y ∈ Pair.window (x+b₀) := by
      simp only [Pair.window,mem_Icc] at E ⊢
      grind
    rw [Pair.flag,indicator_of_mem H]
    exact le_add_of_nonneg_right (Pair.flag_nonneg ..)
  rw [abs_of_nonneg (sub_nonneg.mpr p)] at E
  have H : y ∈ Pair.window (x-b₀) := by
    simp only [Pair.window,mem_Icc] at E ⊢
    grind
  have D : Pair.flag (x-b₀) y = 1 := indicator_of_mem H _
  rw [D]
  exact le_add_of_nonneg_left (Pair.flag_nonneg ..)

include e t

theorem coarse (p : x ∈ mesh) (q : y ∈ mesh) (l : a ∈ First) :
    |truth c a r x y - A.raw a r x y| ≤ 1e6 := by
  have u := low l
  have Q : |1/(2*a)| ≤ 1 := by
    have z : 0 < 2*a := by linarith
    rw [abs_of_pos (one_div_pos.mpr z),div_le_iff₀ z]
    linarith
  have B : |(pairKernel c.b).val x y - (pairKernel b₀).val x y| ≤ 1 := by
    have F := Pair.pair_bound t.pos x y
    have L := Pair.pair_bound Pair.pos x y
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have ⟨D,G⟩ := e.bound (range p q).2.2
  have d := mul_le_mul D (exp_mesh p q (t.side.trans Pair.small.le))
    (abs_nonneg _) (by norm_num)
  have g := mul_le_mul G (exp_mesh p q Pair.small.le) (abs_nonneg _) (by norm_num)
  rw [truth,Plan.raw,add_sub_add_comm,add_sub_add_comm,← mul_sub]
  apply (abs_add_le ..).trans
  apply (add_le_add (abs_add_le ..) (le_refl _)).trans
  apply (add_le_add (add_le_add (abs_sub ..) (e.col p q)) (le_refl _)).trans
  rw [Plan.row,abs_mul,abs_mul,abs_mul]
  linarith only [d,g,mul_le_mul Q B (abs_nonneg _) zero_le_one]

def majorant (x y : ℝ) :=
  (1e-11)^2 + (1e6)^2 * (Pair.flag (x+b₀) y + Pair.flag (x-b₀) y)

theorem pointwise (p : x ∈ mesh) (q : y ∈ mesh) (l : a ∈ First) :
    (truth c a r x y - A.raw a r x y)^2 ≤ majorant x y := by
  unfold majorant
  by_cases h : Off (x-y)
  · apply le_add_of_le_of_nonneg _
      (mul_nonneg (sq_nonneg _) (add_nonneg (Pair.flag_nonneg ..) (Pair.flag_nonneg ..)))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (e.away t p q h) 2
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (e.coarse t p q l) 2).trans
    ((le_mul_of_one_le_right (sq_nonneg _) (large_line h)).trans
      (le_add_of_nonneg_left (sq_nonneg _)))

end Errors
end Trace
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Trace.Errors.pointwise
