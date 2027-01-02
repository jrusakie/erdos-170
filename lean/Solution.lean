/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
-- The ruler condition and minimum below adapt Formal Conjectures, problem 170.
-- This file separates the analytic specification from the proof development.
module

public import Mathlib
public import Ruler170.FocusDetermination

/-!
# The restricted sparse-ruler constant

A set of integer marks in [0,N] must realize every integer distance from
zero through N. Write F(N) for the least cardinality of such a set. The zero
distance condition requires a nonempty ruler even when N = 0.

The first assertion specifies the limit of F(N) / √N by three integral
equations and an explicit neighbourhood, without optimizing over rulers or
measures. All integrals use Lebesgue measure. Both functions extend by zero.
Uniqueness for the equations is asserted only in the stated neighbourhood.

The second assertion concerns finite positive Borel measures supported on
[0,1] whose autocorrelation dominates Lebesgue measure on [-1,1]. It gives
the sharp lower bound for their mass and identifies the two minimizers.
The window and equations imply positivity of the atom, nonnegativity of the
density and integrability of the functions in all three equations.
It makes no assertion about uniqueness of a finite configuration of marks.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace RestrictedRuler170

/-- All distances through N occur as natural-number differences. -/
@[reducible] def covers (N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ k ∈ Finset.range (N + 1), ∃ x ∈ A, ∃ y ∈ A, k = y - x

/-- Rulers are restricted to the N+1 available integer sites. -/
def rulers (N : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (N+1)).powerset.filter (covers N)

theorem all_sites (N : ℕ) : Finset.range (N+1) ∈ rulers N :=
  Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),
    fun k hk => ⟨0, Finset.mem_range.mpr N.succ_pos, k, hk, rfl⟩⟩

/-- The minimum number of marks. -/
def count (N : ℕ) : ℕ :=
  Finset.min' (Finset.image Finset.card (rulers N))
    (Finset.image_nonempty.mpr ⟨Finset.range (N+1), all_sites N⟩)

/-- The polynomial centre of the density window, with the two exterior pieces. -/
def centre (x : ℝ) : ℝ :=
  if x < 0.1602 then 0 else
  if 0.8398 < x then 1.5959 else
  let u := 3*x - 3/2
  1.11 + 0.928*u - 0.352*u^2 - 0.149*u^3 + 0.05*u^4 + 0.009*u^5

/-- Atom a at 0, left endpoint b, zero-extended density h and adjoint w.
The first equation is imposed for every t in [b,1], the adjoint equation
for every x in [b,1]. The scalar constraint sets the integral of w h to one.
The sign of h is a conclusion in minimumAndEquality. -/
def equations (a b : ℝ) (h w : ℝ → ℝ) : Prop :=
  (|a - 0.6266| ≤ 0.017 ∧ b ∈ Icc (0.160103 : ℝ) 0.160297 ∧
   (∀ t ∈ Icc (0 : ℝ) 1, |h t - centre t| ≤ 0.017) ∧
   (∀ t, t ∉ Icc b 1 → h t = 0) ∧ ContinuousOn h (Icc b 1) ∧ h b = 0 ∧
   ∀ t ∈ Icc b 1, a * h t + (∫ x, h x * h (x+t)) = 1) ∧
  ((∃ K : ℝ, ∀ t, |w t| ≤ K) ∧ Measurable w ∧
   (∀ t, t ∉ Icc b 1 → w t = 0) ∧
   ∀ x ∈ Icc b 1, a * w x + (∫ t, w t * (h (x-t) + h (x+t))) = 1) ∧
  1 - (∫ t, w t * h t) = 0

/-- Put the nonnegative part of a at zero and use the nonnegative part of
h as a Lebesgue density. For a solution, neither truncation changes its input. -/
def profile (a : ℝ) (h : ℝ → ℝ) : Measure ℝ :=
  a.toNNReal • Measure.dirac 0 + volume.withDensity (fun x => ENNReal.ofReal (h x))

/-- Pushforward by the reflection in the midpoint of the unit interval. -/
def mirror (μ : Measure ℝ) : Measure ℝ := μ.map (fun x => 1-x)

/-- Support and autocorrelation domination. Finiteness is imposed separately. -/
def feasible (μ : Measure ℝ) : Prop :=
  μ (Icc (0:ℝ) 1)ᶜ = 0 ∧ volume.restrict (Icc (-1:ℝ) 1) ≤ μ.conv (μ.map (fun x ↦ -x))

private theorem specification (a b : ℝ) (h w : ℝ → ℝ) :
    equations a b h w ↔ Ruler170.Stationary.Solution a b h w := by
  constructor
  · rintro ⟨⟨A,B,C,D,E,F,G⟩,⟨P,Q,R,S⟩,T⟩
    exact ⟨⟨A,B,C,D,E,F,G⟩,⟨P,Q,R,S⟩,T⟩
  · rintro ⟨⟨A,B,C,D,E,F,G⟩,⟨P,Q,R,S⟩,T⟩
    exact ⟨⟨A,B,C,D,E,F,G⟩,⟨P,Q,R,S⟩,T⟩

/-- The system has a unique solution in its window, and its mass is the limit. -/
theorem integralLimit :
    ∃ a b h w, equations a b h w ∧
      (∀ a' b' h' w', equations a' b' h' w' → a' = a ∧ b' = b ∧ h' = h ∧ w' = w) ∧
      Tendsto (fun N => count N / √N) atTop (𝓝 (a + ∫ t in Icc b 1, h t)) := by
  obtain ⟨a,b,h,w,H,U,L⟩ := Erdos170.erdos170.integral_limit
  refine ⟨a,b,h,w,(specification a b h w).mpr H,?_,L⟩
  intro a' b' h' w' H'
  exact U a' b' h' w' ((specification a' b' h' w').mp H')

/-- Signs and integrability for every solution of the system, the minimum
mass over all finite feasible measures and the entire equality set. -/
theorem minimumAndEquality (a b : ℝ) (h w : ℝ → ℝ) (E : equations a b h w) :
    0 < a ∧ 0 < b ∧ b < 1 / 2 ∧ (∀ x, 0 ≤ h x) ∧
    Integrable h ∧ Integrable w ∧
    (∀ t : ℝ, Integrable (fun x ↦ h x * h (x+t))) ∧
    (∀ x : ℝ, Integrable (fun t ↦ w t * (h (x-t) + h (x+t)))) ∧
    Integrable (fun t ↦ w t * h t) ∧
    profile a h ≠ mirror (profile a h) ∧
    (∀ μ : Measure ℝ, IsFiniteMeasure μ → feasible μ →
      a + (∫ t in Icc b 1, h t) ≤ μ.real (Icc 0 1)) ∧
    {μ : Measure ℝ | IsFiniteMeasure μ ∧ feasible μ ∧
      μ.real (Icc 0 1) = a + (∫ t in Icc b 1, h t)} =
    {profile a h, mirror (profile a h)} := by
  have S := (specification a b h w).mp E
  have H := S.1
  have W := S.2.1.piece
  refine ⟨H.atom_pos, H.start_pos, H.half, H.nonneg, H.integrable, W.integrable,
    H.piece.product H.integrable, W.kernel_int H.piece, W.pair_int H.integrable, ?_⟩
  rw [← Ruler170.Exact.Short.integral_value S]
  exact ⟨Erdos170.erdos170.distinct_profiles S, Erdos170.erdos170.restricted_lower,
    Erdos170.erdos170.minimizers S⟩

end RestrictedRuler170
end
