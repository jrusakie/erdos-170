module

public import Ruler170.AffineExpansion

/-!
# A certificate involving no residual of a competing measure

One arbitrary signed measure is allowed for the coupled part of
the principal linear coefficient. It is charged to the same two
components as the other two coefficients.
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

def target (v r : ℝ) :=
  if v = 0 then 2.22255*r^2 else
    (Cluster.row v).m v * v - 59*|r| * v + 2.21*r^2

def linearPrice (v : ℝ) := 3.7*√v
def forcePrice (v : ℝ) : ℝ := if v = 0 then 22.747 else 24.5
def ellPrice (v : ℝ) := if v = 0 then 0 else √(0.063032 * (Cluster.row v).j v)*√v

theorem lin_pos (v : ℝ) : 0 ≤ linearPrice v := by unfold linearPrice; positivity
theorem force_pos (v : ℝ) : 0 ≤ forcePrice v := by unfold forcePrice; split <;> norm_num
theorem ell_pos (v : ℝ) : 0 ≤ ellPrice v := by unfold ellPrice; split <;> positivity

def Bounded {k : Tilt} (p : Profiles k) (b : ℝ) (m : X) (c : ℝ) :=
  m = 0 ∨ TestCost p b m c

structure Certificate (u : Front) {k : Tilt} (p : Profiles k) : Prop where
  ell : Bounded p u.b (u.ell k) (ellPrice u.V)
  force : Bounded p u.b (u.force k) (forcePrice u.V)
  core : ∃ m : X, Bounded p u.b m (linearPrice u.V) ∧
    Lower u.shape u.A (u.main k - u.β • m) (target u.V u.β - u.constant k)

theorem Bounded.bound {k : Tilt} {p : Profiles k} {s : Setting}
    (d : Localization.Data s.a s.b s.μ) (w : Corners s) {m : X} {c : ℝ}
    (a : 0 ≤ c) (u : Bounded p s.b m c) :
    |read (residual s) m| ≤ c * √(s.energy k) := by
  rcases u with h|h
  · rw [h,map_zero,abs_zero]
    exact mul_nonneg a (Real.sqrt_nonneg _)
  exact paid p s d w a h

end Ruler170.Affine
#print axioms Ruler170.Affine.Bounded.bound
