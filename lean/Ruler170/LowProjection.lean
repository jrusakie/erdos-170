module

public import Ruler170.TwoVertices
public import Ruler170.ProjectedForm
public import Ruler170.OperatorTests
public import Ruler170.ShareZero
public import Ruler170.FormRecipe
public import Ruler170.TraceSign

/-!
# Projection at the two lower endpoints

Keep the original projected forms and their full lower margin. The charge
is bounded separately for each supported signal, before summation. The
absolute value in this estimate does not enter the lower comparison.
-/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Spectral

/-- Only supported signals enter the charge estimate. -/
def ChargeBound : Prop :=
  ∀ b : ℝ, 0.16 ≤ b → ∀ f : ℝ → ℝ, Signal f →
    (∀ x ∉ Icc (b-0.055) 1.055, f x = 0) →
    (∫ z, tested f z ∂Split.base b) ≤ 0.1582 * weight f

namespace Grid

structure LowValid (G : Grid) : Prop where
  positive : ∀ x, 0 ≤ Gram.value G.D x
  gap : 0 < G.g 0.6219
  two : ∀ r ∈ ({-0.0048,0.0071} : Set ℝ),
    Gram.Test (Gram.schur (G.M 0.6219 r) G.D 0.6219 (G.g 0.6219))

theorem LowValid.form_bound {G : Grid} {f : ℝ → ℝ} (v : G.LowValid) (h : Regular f)
    (r : ℝ) (hr : r ∈ ({-0.0048,0.0071} : Set ℝ)) :
    0.00593 * weight f ≤ G.lower 0.6219 r f := by
  rw [← split f]
  have n : 0 ≤ Gram.coupling G.D 0.6219 (coeff f) := by
    have := v.positive (coeff f)
    have := Gram.norm2_nonneg (coeff f)
    unfold Gram.coupling
    positivity
  have cross := (neg_sq (√(rest f * Gram.coupling G.D 0.6219 (coeff f)))).trans
    (sq_sqrt (mul_nonneg h.bessel n))
  apply Gram.compressed (v.two r hr) v.gap h.bessel n cross.le le_rfl
  rw [lower,split,mul_neg,← sub_eq_add_neg]

end Grid

theorem Samples.charge_of_components {σ : Measure ℝ} [IsFiniteMeasure σ]
    {F : Signals} {b : ℝ} (h : Samples σ F)
    (upper : ∀ i, (∫ z, tested (F i) z ∂Split.base b) ≤ 0.1582 * weight (F i)) :
    charge b σ ≤ 0.1582 * σ.real univ := by
  rw [← h.sum,Finset.mul_sum]
  exact (h.charge_le b).trans (Finset.sum_le_sum fun i _ ↦ upper i)

end Ruler170.Spectral

namespace Ruler170.Wirtinger.Trace

theorem Plan.low_valid (A : Plan) (signs : ∀ r ∈ Second, Sign (A.sign 0.6219 r)) :
    A.grid.LowValid :=
  ⟨Band.certified.nonneg,gap_pos (a := 0.6219) (by simp [First]),
    fun r hr ↦ (signs r hr).test (A.sign_symm 0.6219 r)⟩

end Ruler170.Wirtinger.Trace

namespace Ruler170.Borel.Smoothed
open Ruler170.Spectral

theorem low_frequencies {s : Setting} (u : Smoothed s) {G : Grid} {x y : ℝ}
    {σ : Measure ℝ} [IsFiniteMeasure σ] {F : Signals} (v : G.LowValid)
    (waves : u.Wave σ) (samples : Samples σ F) (tail : s.A*loss s.V σ ≤ leakage s.V)
    (upper : ∀ i, (∫ z, tested (F i) z ∂Split.base s.b) ≤ 0.1582 * Spectral.weight (F i))
    (lower : ∀ r ∈ ({-0.0048,0.0071} : Set ℝ),
      (∑ i, G.lower 0.6219 r (F i)) ≤ u.trialForm σ 0.6219 r - u.needed x y) :
    u.LowFrequencies u.totalPower x y σ := by
  have m : σ.real univ = u.totalPower := waves.mass
  refine ⟨m,waves.front,waves.density,?_,tail,?_⟩
  · rw [← m]
    exact samples.charge_of_components upper
  intro r hr
  change u.needed x y + 0.00593*u.totalPower ≤ u.trialForm σ 0.6219 r
  rw [add_comm,← le_sub_iff_add_le]
  refine le_trans ?_ (lower r hr)
  rw [← samples.sum.trans m,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ v.form_bound (samples.regular i) r hr

end Ruler170.Borel.Smoothed

namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares
open Ruler170.Wirtinger.Trace (Plan Sign Second)

/-- No upper projection comparison and no large-a vertices. -/
def Recipe.LowComparison (c : Recipe) (G : Grid) : Prop :=
  ∀ f, Signal f → c.supported f → ∀ r ∈ Second, G.lower 0.6219 r f ≤ c.value 0.6219 r f

theorem parts_of_projection {G : Grid} (v : G.LowValid) (bound : ChargeBound)
    {k : Tilt} (p : Profiles k) (s : Setting) (w : Corners s) (A : Axes)
    (d : Localization.Data s.a s.b s.μ) (l : 0.62660077360 ≤ s.a) (b : 0.16 ≤ s.b)
    (ok : p.Admissible s.V) (e : ResidualTests s.b s.h s.p)
    (direct : (s.tests d k w).Direct (s.energy k))
    (cmp : (recipe s w A).LowComparison G) :
    (s.tests d k w).Parts (s.energy k) (p.horizontal A s) (p.vertical A s) := by
  let F := s.components p.T
  let u := s.tests d k w
  have fin : IsFiniteMeasure (distribution F) := finite_distribution (s.regular p.T)
  have waves : u.Wave (distribution F) := s.lag_wave p.match_H u rfl
  have samples : Samples (distribution F) F :=
    canonical (s.regular p.T) (fun i ↦ (s.valid p.T i).good)
  refine u.parts_of_low d l (σ := distribution F) ?_ direct
  refine u.low_frequencies v waves samples (s.leakage_bound d l ok.kernel e) ?_ ?_
  · intro i
    exact bound s.b b (F i) (s.valid p.T i) (supported p s w A i)
  intro r hr
  change (∑ i, G.lower 0.6219 r (s.components p.T i)) ≤
    (s.tests d k w).trialForm (distribution (s.components p.T)) 0.6219 r -
    (s.tests d k w).needed (p.horizontal A s) (p.vertical A s)
  rw [form_sum p s w A d ok.1]
  exact Finset.sum_le_sum fun i _ ↦ cmp _ (s.valid p.T i) (supported p s w A i) r hr

theorem parts_of_signs (P : Plan) (signs : ∀ r ∈ Second, Sign (P.sign 0.6219 r))
    (bound : ChargeBound) {k : Tilt} (p : Profiles k) (s : Setting) (w : Corners s) (A : Axes)
    (d : Localization.Data s.a s.b s.μ) (l : 0.62660077360 ≤ s.a) (b : 0.16 ≤ s.b)
    (ok : p.Admissible s.V) (e : ResidualTests s.b s.h s.p)
    (direct : (s.tests d k w).Direct (s.energy k))
    (cmp : (recipe s w A).LowComparison P.grid) :
    (s.tests d k w).Parts (s.energy k) (p.horizontal A s) (p.vertical A s) :=
  parts_of_projection (P.low_valid signs) bound p s w A d l b ok e direct cmp

end Ruler170.Forms

#check @Ruler170.Wirtinger.Trace.Plan.low_valid
#check @Ruler170.Borel.Smoothed.low_frequencies
#check @Ruler170.Forms.parts_of_signs
#print axioms Ruler170.Spectral.Grid.LowValid.form_bound
#print axioms Ruler170.Spectral.Samples.charge_of_components
#print axioms Ruler170.Wirtinger.Trace.Plan.low_valid
#print axioms Ruler170.Borel.Smoothed.low_frequencies
#print axioms Ruler170.Forms.parts_of_projection
#print axioms Ruler170.Forms.parts_of_signs
