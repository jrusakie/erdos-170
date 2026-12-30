module

public import Ruler170.EncloseFirst

/-!
# Endpoint and signed area of the slope

The terminal value is exactly minus the reciprocal square of a.
The normalized moment identity works with the rescaled slope.
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

theorem first {f : Data} (h : f.valid = true) : f.val b₀ = (zeroValue f : ℝ) := by
  have K := Data.ok h
  rw [Data.val,zeroValue]
  cases e : f.rows with
  | nil =>
    rw [e] at K
    have I : knot = B := of_decide_eq_true K
    exact ((show knot ≠ B by decide +kernel) I).elim
  | cons u us =>
    rw [e] at K
    obtain ⟨l,a,_⟩ := Chain.cons K
    have L : b₀ = edge u.l := by rw [l,knot_eq]
    have m : b₀ ∈ domain u := by
      have g := edge_lt.mpr (valid u a)
      rw [L,domain]
      split
      · exact ⟨le_rfl,g.le⟩
      exact ⟨le_rfl,g⟩
    rw [Chain.value K List.mem_cons_self m,height,L,arg_zero u a,atLeft_eval]
    simp only [Rat.cast_div,Rat.cast_intCast,Data.denom,Int.cast_mul,Int.cast_natCast,div_div]
    push_cast
    rfl

def area (f : Data) : ℚ := (numerator f.rows:ℚ) / denominator / f.scale

theorem integral {f : Data} (h : f.valid = true) : (∫ x, f.val x) = (area f:ℝ) := by
  have E := (evaluate f.rows (Chain.sizes (Data.ok h))).2
  simp only [Data.val,Chain.packed,integral_div,E,area,Rat.cast_div,Rat.cast_intCast,
    Rat.cast_natCast]

theorem h_node : |seed.val b₀| ≤ 3.115e-44 := by
  have E : |zeroValue forward| ≤ 3.115e-44 := by decide +kernel
  rw [← seed_eq,first forward_ok]
  simpa only [Rat.cast_abs,Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr E

theorem p_origin : 5.2829 ≤ slope.val b₀ := by
  have E : 5.2829 ≤ zeroValue slope := by decide +kernel
  rw [first slope_ok]
  simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr E

theorem p_area : |1+(∫ x, slope.val x)+7.02333e-40| ≤ 1e-45 := by
  have E : |1+area slope+7.02333e-40| ≤ 1e-45 := by decide +kernel
  rw [integral slope_ok]
  simpa only [Rat.cast_abs,Rat.cast_add,Rat.cast_one,Rat.cast_ofScientific] using
    (Rat.cast_le (K := ℝ)).mpr E

end Ruler170.Enclose
#print axioms Ruler170.Enclose.p_area
