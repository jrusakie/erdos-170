module
import Ruler170.Attainment
/-! Negative control for the analytic reduction. -/
open Ruler170.Stationary Erdos170
open scoped Topology
section
variable {h v p : ℝ → ℝ} (t : Tables h v p) (L : Ruler170.Branches.Certificate)
variable (B : Ruler170.Borel.BlockTests)
include t L B in
example : erdos170.answer = number ∧
    Filter.Tendsto (fun n => F n / √n) Filter.atTop (𝓝 number) ∧ (∃! c, Value c) :=
  erdos170.by_equations t L B
include t L in
example : erdos170.answer = number ∧
    Filter.Tendsto (fun n => F n / √n) Filter.atTop (𝓝 number) ∧ (∃! c, Value c) :=
  erdos170.by_equations t L
end
