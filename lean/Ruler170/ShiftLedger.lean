module

public import Ruler170.ShiftBill

/-! Suma de bandas adyacentes hasta 1,11 con el precio de la rampa una sola vez. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes Stationary Stationary.Solution
namespace Shift

open Wide Wide.Kink Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

inductive Ledger (k : ℝ) : ℕ → List Spline.Zone → ℝ → Prop
  | nil : Ledger k 111 [] 0
  | cons {w : Spline.Zone} {g : List Spline.Zone} {r p : ℝ} (t : Ticket w k r)
      (rest : Ledger k w.hi g p) : Ledger k w.lo (w :: g) (r+p)

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem ledger_sum {f : Test} {q : Spline.Data} {i : ℤ}
    (e : Spline.Accurate f.val q i) {c k : ℝ} (hj : |Spline.coef i| ≤ c)
    (hk : c = 0 ∨ k = -4) (hv : (1e-7:ℝ) ≤ u.V)
    {g : List Spline.Zone} (b : Spline.Bounded q g)
    {n : ℕ} {p : ℝ} (s : Ledger k n g p) :
    (∫ x in Spline.start n..Spline.start 111, flow u f k c x) ≤ u.V^2 * p := by
  induction s with
  | nil => simp
  | @cons w g r p t rest ih =>
    have h := flow_pay d e hj hk hv b (List.mem_cons_self (a := w) (l := g)) t
    have j := ih (fun w hw ↦ b _ (List.mem_cons_of_mem _ hw))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (flow_int d f k c (Spline.start w.lo) (Spline.start w.hi)) (flow_int d f k c _ _),
      mul_add]
    exact add_le_add h j

theorem ledger_price {f : Test} {q : Spline.Data} {i : ℤ}
    (e : Spline.Accurate f.val q i) {c k : ℝ} (hj : |Spline.coef i| ≤ c)
    (hk : c = 0 ∨ k = -4) (hv : (1e-7:ℝ) ≤ u.V)
    {g : List Spline.Zone} (b : Spline.Bounded q g)
    {p : ℝ} (s : Ledger k 5 g p) :
    Wide.weighted (mean u.law f-f) k ≤ u.V^2 * p + peak c u.V * u.V := by
  have h := ledger_sum d e hj hk hv b s
  rw [show Spline.start 5 = 0.05 by norm_num [Spline.start_eq],
      show Spline.start 111 = 1.11 by norm_num [Spline.start_eq],
      intervalIntegral.integral_of_le (by norm_num : (0.05:ℝ) ≤ 1.11)] at h
  have t := (bump_int d (edge Spline.pivot) 0.05 1.11).const_mul (peak c u.V)
  unfold flow at h
  rw [integral_sub (Wide.flux_int _ _ _ _).1 t,integral_const_mul] at h
  rw [Wide.weighted,intervalIntegral.integral_of_le (by norm_num : (0.05:ℝ) ≤ 1.11)]
  exact (sub_le_iff_le_add.mp h).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (bump_mass d _ _ _) (peak_nonneg ((abs_nonneg _).trans hj) (Gap.law_pos d))))

end Shift

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Shift.ledger_sum
#check @Shift.ledger_price
#print axioms Shift.ledger_sum
#print axioms Shift.ledger_price
