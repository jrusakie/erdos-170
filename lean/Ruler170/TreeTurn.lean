module

public import Ruler170.PositiveResult
public import Ruler170.TreePrograms

/-!
# A single positive semicircle suffices for localization

The frequency suggested in notice 2-1 is used only in the last two
theorems. Each derivation is interpreted on the same pair of measures
with its own schedule. Only the left mass bound passes between them.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section

namespace Ruler170.Harmonic
open Reduction

theorem phase.mirror {μ : Measure ℝ} {t θ : ℝ} (h : phase μ t θ) :
    phase (reflect μ) t (-θ) := by
  unfold phase Polar
  rw [(mirrored μ t).1,(mirrored μ t).2,neg_sq,cos_neg,sin_neg,mul_neg,neg_inj]
  exact h

theorem mirror_sector {μ : Measure ℝ} {t : ℝ}
    (h : ∃ θ ∈ Icc (-π) 0, phase μ t θ) :
    sector (reflect μ) t (π/2) (π/2) := by
  obtain ⟨θ,⟨lo,hi⟩,p⟩ := h
  exact ⟨-θ,p.mirror,abs_le.mpr ⟨by linarith only [hi],by linarith only [lo]⟩⟩

/-- This includes the endpoints and does not divide by the modulus. -/
theorem positive_sector (μ : Measure ℝ) (t : ℝ) :
    sector μ t (π/2) (π/2) ∨ sector (reflect μ) t (π/2) (π/2) := by
  rcases orientation μ t with h|h
  · exact Or.inr (mirror_sector h)
  have e := mirror_sector h
  rw [involution] at e
  exact Or.inl e

end Ruler170.Harmonic

namespace Ruler170.Branches.Trees
open Ruler170.Borel Harmonic SparseRulers Reduction Ruler170.Localization

variable {p q : Schedule} {t : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem Derives.left_of_sector
    (orient : Derives p [Fact.arc t (π/2) (π/2)] [[leftHalf]])
    (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    (s : sector μ t (π/2) (π/2)) : leftHalf.Holds μ (fold μ) := by
  have H : (Fact.arc t (π/2) (π/2)).Holds μ (fold μ) := s
  obtain ⟨Γ,hΓ,u⟩ := orient.sound (frame p hf hc) (mem_ae_iff.mpr hf.1) (supported hf)
    ((cons μ (fold μ)).mpr ⟨H,nil μ (fold μ)⟩)
  rw [List.mem_singleton.mp hΓ] at u
  exact u leftHalf List.mem_cons_self

theorem Derives.located_of_left (loc : Derives q [leftHalf] requested)
    (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    (h : leftHalf.Holds μ (fold μ)) : Located μ := by
  have m := frame q hf hc
  have mass : μ.real univ ≤ 2 := le_of_sq_le_sq (m.cap.trans (by norm_num)) (by norm_num)
  have out := loc.sound m (mem_ae_iff.mpr hf.1) (supported hf)
    ((cons μ (fold μ)).mpr ⟨h,nil μ (fold μ)⟩)
  rw [requested_eq] at out
  have rows := result μ (fold μ) (read_all μ (fold μ) mass out)
  rw [Coordinates,even hf (by norm_num : (0:ℝ) < 0.16),
    even hf (by norm_num : (0:ℝ) < 0.20),even hf (by norm_num : (0:ℝ) < 0.40)] at rows
  exact rows

theorem turn_localization (orient : Derives p [Fact.arc t (π/2) (π/2)] [[leftHalf]])
    (loc : Derives q [leftHalf] requested) : LocalizationTest := by
  intro ν fin hf hc
  rcases positive_sector ν t with s|s
  · exact Or.inl (loc.located_of_left hf hc (orient.left_of_sector hf hc s))
  have hr := reflect_feasible hf
  have cut : ((reflect ν).real (Icc 0 1))^2 ≤ 2.43677664 := by
    rw [mass_reflect]
    exact hc
  exact Or.inr (loc.located_of_left hr cut (orient.left_of_sector hr cut s))

end Ruler170.Branches.Trees

namespace Erdos170
open Filter Ruler170 Ruler170.Exact Ruler170.PolynomialTrial Ruler170.Wirtinger.Trace
open Ruler170.Branches Ruler170.Branches.Trees Ruler170.Harmonic
open scoped Topology

theorem erdos170.turn_lower {p q : Schedule}
    (orient : Derives p [Fact.arc (9*freq/4) (π/2) (π/2)] [[leftHalf]])
    (loc : Derives q [leftHalf] requested) {B : Source} (g : Affine.PositiveProgram B) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) :=
  erdos170.positive_lower (turn_localization orient loc) g

theorem erdos170.turn_value {p q : Schedule}
    (orient : Derives p [Fact.arc (9*freq/4) (π/2) (π/2)] [[leftHalf]])
    (loc : Derives q [leftHalf] requested) {B : Source} (g : Affine.PositiveProgram B) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ n : ℕ, |(Short.value n : ℝ) - erdos170.answer| < (1/2:ℝ)^n :=
  erdos170.value_from_lower (erdos170.turn_lower orient loc g)

end Erdos170

#check @Ruler170.Harmonic.positive_sector
#check @Ruler170.Branches.Trees.Derives.left_of_sector
#check @Ruler170.Branches.Trees.Derives.located_of_left
#check @Ruler170.Branches.Trees.turn_localization
#check @Erdos170.erdos170.turn_lower
#check @Erdos170.erdos170.turn_value
#print axioms Ruler170.Harmonic.positive_sector
#print axioms Ruler170.Branches.Trees.Derives.left_of_sector
#print axioms Ruler170.Branches.Trees.Derives.located_of_left
#print axioms Ruler170.Branches.Trees.turn_localization
#print axioms Erdos170.erdos170.turn_lower
#print axioms Erdos170.erdos170.turn_value
