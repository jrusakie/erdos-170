module

public import Ruler170.AffineHahn

/-!
# The negative mass of a finite signed action

The supremum involves all Borel sets. It is finite and attained,
and its price is exact without regularity of the competing density.
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

def lossSet (m : X) : Set ℝ :=
  {z | ∃ (s : Set ℝ) (t : MeasurableSet s), z = -read (Branches.window s t) m}

def negative (m : X) : ℝ := sSup (lossSet m)

namespace Worst

theorem upper (P N : Measure ℝ) [IsFiniteMeasure P] [IsFiniteMeasure N] :
    N.real univ ∈ upperBounds (lossSet (lift P - lift N)) := by
  rintro z ⟨s,t,rfl⟩
  rw [minus,evaluate_set,evaluate_set]
  linarith only [measureReal_nonneg (μ := P) (s := s),
    measureReal_mono (μ := N) (subset_univ s)]

theorem maximum (m : X) : IsGreatest (lossSet m) (negative m) := by
  obtain ⟨P,N,i,j,s,t,h,E⟩ := attains m
  have H : IsGreatest (lossSet m) (N.real univ) := by
    refine ⟨⟨s,t,by rw [E,neg_neg]⟩,?_⟩
    rw [h]
    exact upper P N
  rw [negative,H.csSup_eq]
  exact H

theorem exact_mass (m : X) :
    ∃ (P N : Measure ℝ) (_ : IsFiniteMeasure P) (_ : IsFiniteMeasure N),
      m = lift P - lift N ∧ negative m = N.real univ := by
  obtain ⟨P,N,i,j,s,t,rfl,E⟩ := attains m
  exact ⟨P,N,i,j,rfl,(maximum _).unique ⟨⟨s,t,by rw [E,neg_neg]⟩,upper P N⟩⟩

end Worst

theorem lower_iff {a : ℝ} (ha : 0 < a) (u : Test) (m : X) (c : ℝ) :
    Lower u a m c ↔ c ≤ -read u m - negative m / a := by
  constructor
  · rintro ⟨P,N,i,j,rfl,g⟩
    exact g.trans (sub_le_sub_left (div_le_div_of_nonneg_right
      (Worst.upper P N (Worst.maximum _).1) ha.le) _)
  · intro h
    obtain ⟨P,N,i,j,H,E⟩ := Worst.exact_mass m
    exact ⟨P,N,i,j,H,E ▸ h⟩

end Ruler170.Affine
#print axioms Ruler170.Affine.lower_iff
