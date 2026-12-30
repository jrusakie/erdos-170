module

public import Ruler170.FilterSign

/-! Condiciones de contacto y de altura en las unidades del perfil. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Filtration
open Wide.Kink




def LocalContact (p : Pair) (w C E : ℝ) :=
  ∀ z ∈ Icc (0:ℝ) (2*w), kernel p 0 0 - kernel p 0 z ≤ C/2*z^2 + E*z

theorem plain_ends {p : Pair} {w z : ℝ} (s : ∀ i, Support w (p i)) (h : 2*w ≤ z) :
    kernel p 0 z = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ integral_eq_zero_of_ae ?_
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ -w from by simp [ae_iff]] with x j
  change p i x * tilted 0 (p i) (x+z) = 0
  by_cases a : x ∈ Icc (-w) w
  · have l := lt_of_le_of_ne a.1 (Ne.symm j)
    have H : x+z ∉ Icc (-w) w := fun b ↦ by linarith only [b.2,l,h]
    simp only [tilted_zero,(s i).off _ H,mul_zero]
  rw [(s i).off _ a,zero_mul]

variable {r C E w : ℝ} {p : Pair}

theorem zoom_diagonal (h : 0 < r) (s : ∀ i, Support w (p i)) (u : 0 ≤ w)
    (a : 0 ≤ C) (b : 0 ≤ E) (j : LocalContact p w C E) :
    Diagonal (zoom r p) (C/r^3) (E/r^2) := by
  intro z hz
  have H (t : ℝ) (l : 0 ≤ t) : kernel p 0 0 - kernel p 0 t ≤ C/2*t^2 + E*t := by
    rcases le_or_gt t (2*w) with l'|l'
    · exact j t ⟨l,l'⟩
    have d := j (2*w) ⟨by positivity,le_rfl⟩
    rw [plain_ends s le_rfl] at d
    rw [plain_ends s l'.le]
    exact d.trans (add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) l'.le _) (by positivity))
      (mul_le_mul_of_nonneg_left l'.le b))
  rw [zoom_plain h,zoom_plain h,zero_div,← sub_div]
  refine (div_le_div_of_nonneg_right (H _ (div_nonneg hz.1 h.le)) h.le).trans_eq ?_
  field_simp

theorem zoom_safe {v : ℝ} (h : 0 < r) (s : ∀ i, Support w (p i)) (u : 0 ≤ w)
    (a : 0 ≤ C) (b : 0 ≤ E) (j : LocalContact p w C E)
    (g : C/r^3*v^2 + E/r^2*v*√(2*v) ≤ 0.000041)
    (l : kernel p 0 0/r*v^2 ≤ 8.1e-9) : Safe (zoom r p) v := by
  refine Or.inr ⟨_,_,div_nonneg a (by positivity),div_nonneg b (by positivity),
    zoom_diagonal h s u a b j,g,?_⟩
  rwa [zoom_plain h,zero_div]

end Filtration

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Filtration.plain_ends
#check @Filtration.zoom_diagonal
#check @Filtration.zoom_safe
#print axioms Filtration.plain_ends
#print axioms Filtration.zoom_diagonal
#print axioms Filtration.zoom_safe
