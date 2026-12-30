module

public import Ruler170.EncloseDivide

/-!
# The corrector and the derivative conventions at the corners
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

noncomputable section

open Filter
open scoped Topology

def v (x : ℝ) := if x < b₀ then 0 else P₁ (min top x)
def ramp (a x : ℝ) := max (x-a) 0
def G (x : ℝ) := 3.07*ramp b₀ x + 2.75*((ramp b₀ x)^2 - (ramp (2*b₀) x)^2)
def S (x : ℝ) := if x < b₀ then 0 else 3.07+5.5*(min (2*b₀) x - b₀)
def terminal : ℝ := 3.07 + 5.5*b₀

theorem v_mid {x : ℝ} (h : x ∈ Icc b₀ top) : v x = P₁ x := by
  rw [v,ite_eq_right h.1.not_gt,min_eq_right h.2]

theorem v_late {x : ℝ} (h : top ≤ x) : v x = 0 := by
  rw [v,ite_eq_right (b_mid.le.trans h).not_gt,min_eq_left h,p_right]

theorem S_mid {x : ℝ} (h : x ∈ Icc b₀ (2*b₀)) : S x = 3.07+5.5*(x-b₀) := by
  rw [S,ite_eq_right h.1.not_gt,min_eq_right h.2]

theorem S_late {x : ℝ} (h : 2*b₀ ≤ x) : S x = terminal := by
  rw [S,ite_eq_right (b_pair.le.trans h).not_gt,min_eq_left h,terminal]
  ring

theorem g_reg : Regular g v := by
  have C : Continuous poly := continuous_iff_continuousAt.mpr fun x ↦ (poly_D x).continuousAt
  constructor
  · exact C.comp (continuous_const.min (continuous_const.max continuous_id))
  intro x a _ e
  rcases a.lt_or_gt with h|h
  · rw [v,ite_eq_left h]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with z hz
    exact ga (le_of_lt hz)
  rcases e.lt_or_gt with q|q
  · rw [v_mid ⟨h.le,q.le⟩]
    apply (poly_D x).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds h q] with z hz
    exact gb (Ioo_subset_Icc_self hz)
  rw [v_late q.le]
  apply (hasDerivAt_const x (1.59591266004424:ℝ)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds q] with z hz
  exact gc (le_of_lt hz)

theorem ramp_D {a x : ℝ} (p : x ≠ a) :
    HasDerivAt (ramp a) (if x < a then 0 else 1) x := by
  rcases p.lt_or_gt with h|h
  · rw [ite_eq_left h]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with z hz
    exact max_eq_right (sub_nonpos.mpr (le_of_lt hz))
  rw [ite_eq_right h.not_gt]
  apply ((hasDerivAt_id' x).sub_const a).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with z hz
  exact max_eq_left (sub_nonneg.mpr (le_of_lt hz))

end

end Ruler170.Enclose
#print axioms Ruler170.Enclose.g_reg
