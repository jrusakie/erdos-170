module

public import Ruler170.ChargeEstimate
public import Ruler170.TraceGeometryTests

/-!
# Comparison on the two lower forms

The support and the two line estimates suffice for the comparison of
individual signals. Signs are used only afterwards, on the same plan.
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Wirtinger.Trace
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares
open Ruler170.Stationary (a₀ b₀)

theorem Near.lower {b : ℝ} (n : Near b) : 0.16019716 ≤ b := by
  have H : 0.16019716 ≤ b₀ - Pair.ε := by norm_num [b₀,Pair.ε]
  linarith only [H,n.small]

theorem Near.frame {c : Recipe} (n : Near c.b) {f : ℝ → ℝ}
    (h : Signal f) (s : c.supported f) : Frame f :=
  ⟨h,fun x e ↦ s x (fun j ↦ e (padded n.lower j))⟩

theorem near_of_arc {h v f : ℝ → ℝ} (t : Stationary.Arc h v f) (s : Setting) :
    0.62660077360 ≤ s.a ∧ Near s.b := by
  have H := t.locate s.sol
  have E : 0.62660077360 ≤ a₀ := by norm_num [a₀]
  exact ⟨E.trans (sub_pos.mp H.1).le,s.b_pos,(sub_pos.mp H.2.2.1).le,H.2.2.2.1.le⟩

namespace Plan
variable (P : Plan)

structure LowGeometry : Prop where
  directions : Forms.small P.axes
  lines : ∀ r ∈ Second, ∃ d : Jet (P.kernel 0.6219 r), d.Fits 0.00243
  signs : ∀ r ∈ Second, Sign (P.sign 0.6219 r)

theorem low_comparison {c : Recipe} (u : c.Regular) (n : Near c.b)
    (p : P.Precision c) (dirs : Forms.small P.axes)
    (lines : ∀ r ∈ Second, ∃ d : Jet (P.kernel 0.6219 r), d.Fits 0.00243) :
    c.LowComparison P.grid := by
  intro f h s r hr
  have q := n.frame (c := c) h s
  obtain ⟨d,k⟩ := lines r hr
  have e := (p.profiles r hr).spatial_error n u (show (0.6219:ℝ) ∈ First by simp [First])
  apply lower_estimate (P := P.grid) (a := 0.6219) (r := r) (c := c)
    dirs Band.certified Forms.positive (d.omitted k) (by norm_num) q
  · rw [P.shift_eq]
    exact P.assembled 0.6219 r
  rw [P.shift_eq]
  exact replacement u p.axes e q

theorem parts_of_low_geometry (g : P.LowGeometry)
    {h v f : ℝ → ℝ} (t : Stationary.Arc h v f)
    {k : Tilt} (p : Profiles k) (s : Setting) (w : Corners s) (A : Axes)
    (d : Localization.Data s.a s.b s.μ) (ok : p.Admissible s.V)
    (e : ResidualTests s.b s.h s.p) (direct : (s.tests d k w).Direct (s.energy k))
    (fit : P.Precision (recipe s w A)) :
    (s.tests d k w).Parts (s.energy k) (p.horizontal A s) (p.vertical A s) := by
  obtain ⟨l,n⟩ := near_of_arc t s
  have b : 0.16 ≤ s.b := le_trans (by norm_num) n.lower
  exact parts_of_two_signs P g.signs p s w A d l b ok e direct
    (P.low_comparison (regular s w A) n fit g.directions g.lines)

end Plan
end Ruler170.Wirtinger.Trace

#check @Ruler170.Wirtinger.Trace.Near.lower
#check @Ruler170.Wirtinger.Trace.near_of_arc
#check @Ruler170.Wirtinger.Trace.Plan.LowGeometry.mk
#check @Ruler170.Wirtinger.Trace.Plan.low_comparison
#check @Ruler170.Wirtinger.Trace.Plan.parts_of_low_geometry
#print axioms Ruler170.Wirtinger.Trace.Near.lower
#print axioms Ruler170.Wirtinger.Trace.Near.frame
#print axioms Ruler170.Wirtinger.Trace.near_of_arc
#print axioms Ruler170.Wirtinger.Trace.Plan.low_comparison
#print axioms Ruler170.Wirtinger.Trace.Plan.parts_of_low_geometry
