module

public import Ruler170.WeightMoments

/-! The integer inequalities imply feasibility at every real lag.
The inequality at the right endpoint of a cell covers the entire cell. -/

@[expose] public section
open Real MeasureTheory Set
open Finset (range)
noncomputable section
namespace Ruler170.Weights

variable {m : ℕ} (hm : 0 < m) {v : ℕ → ℕ} {A : ℕ}
include hm

theorem Ordered.mono (o : Ordered m v) : MonotoneOn (density m v) (Iic 1) := by
  intro x hx y hy hxy
  by_cases u : 0 ≤ x
  · have H : index m x ≤ index m y :=
      Nat.sub_le_sub_right (Nat.ceil_mono (mul_le_mul_of_nonneg_right hxy (by positivity))) 1
    have V := o _ (Finset.mem_range.mpr (index_lt hm hx)) _
      (Finset.mem_range.mpr (index_lt hm hy)) H
    rw [density,indicator_of_mem (show x ∈ Icc (0:ℝ) 1 from ⟨u,hx⟩),
      indicator_of_mem (show y ∈ Icc (0:ℝ) 1 from ⟨u.trans hxy,hy⟩)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast V) (by positivity)
  rw [density,indicator_of_notMem (show x ∉ Icc (0:ℝ) 1 from fun h ↦ u h.1)]
  exact density_nonneg hm _ _

theorem Ordered.decreasing (o : Ordered m v) {r t : ℝ} (hr : 0 ≤ r) (ht : r ≤ t) :
    phi (density m v) t ≤ phi (density m v) r := by
  have P := (trial hm v 0).piece
  rw [← Profile.phi_even t,← Profile.phi_even r]
  apply integral_mono (P.product P.integrable (-t)) (P.product P.integrable (-r))
  intro x
  by_cases hx : x ≤ 1
  · apply mul_le_mul_of_nonneg_left _ (density_nonneg hm v x)
    exact o.mono hm (show x + -t ≤ 1 by linarith) (show x + -r ≤ 1 by linarith)
      (by linarith)
  change density m v x * density m v (x + -t) ≤ density m v x * density m v (x + -r)
  rw [P.off _ (fun h ↦ hx h.2),zero_mul,zero_mul]

theorem Valid.lag (h : Valid m A v) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    1 ≤ (A:ℝ)/m^2 * density m v t + phi (density m v) t := by
  let j := index m t
  have p := h.2 j (Finset.mem_range.mpr (index_lt hm ht.2))
  have b : 1 ≤ (tally m A v j:ℝ)/m^3 := by
    rw [le_div_iff₀ (by positivity : 0 < (m:ℝ)^3),one_mul]
    exact_mod_cast p
  rw [tally_eq hm] at b
  rw [density,indicator_of_mem ht]
  exact b.trans (add_le_add_right (h.1.decreasing hm ht.1 (right_edge hm ht.2).1) _)

theorem Valid.feasible (h : Valid m A v) :
    SparseRulers.Feasible (Profile.measure ((A:ℝ)/m^2) (density m v)) := by
  have P (x : ℝ) := mul_nonneg (by positivity : 0 ≤ (A:ℝ)/m^2) (density_nonneg hm v x)
  apply (trial hm v A).feasible
  rintro t ⟨l,r⟩
  rcases le_total 0 t with s|s
  · linarith only [h.lag hm t ⟨s,r⟩,P (-t)]
  have H := h.lag hm (-t) ⟨neg_nonneg.mpr s,by linarith only [l]⟩
  rw [Profile.phi_even] at H
  linarith only [H,P t]

end Ruler170.Weights
#print axioms Ruler170.Weights.Valid.lag
#print axioms Ruler170.Weights.Valid.feasible
