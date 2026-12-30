module

public import Ruler170.BandCost
public import Ruler170.WideBlocks

/-!
# A linear mass loss for the missing length

Apply localization to the full repair. Retain the atom and discard the
terminal filling before using the three block estimates. The remaining
density need not dominate length at the ends of the difference interval.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Bands
open Reduction Windows Ruler170.Dual SparseRulers

theorem Guard.bound {r : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] (h : Guard μ r)
    (price : 1-r ≤ 2e-20) (hr : r < 1)
    {H V P : ℝ → ℝ} (T : Stationary.Tables H V P)
    (loc : Branches.Certificate) (blocks : Borel.WideBlocks) :
    Stationary.number ≤ μ.real (Icc 0 1) + 4000000000*(1-r) := by
  have n : 0 ≤ 1-r := sub_nonneg.mpr hr.le
  rcases le_total Stationary.number (μ.real (Icc 0 1)) with D|D
  · exact D.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨ξ,ν,i,j,e,hf,l,E,m,c,M⟩ := h.extend price hr (D.trans T.arc.enclosure.2.1)
  obtain ⟨a,b,f,w,S,Q⟩ := T.select.1
  obtain ⟨al,au,bl,bu⟩ := T.narrow S
  obtain ⟨p,R⟩ := (T.variation S.1).exists
  have A (σ : Measure ℝ) [IsFiniteMeasure σ] (hs : Feasible σ) (u : Localization.Located σ) :
      Localization.Data a b σ := by
    obtain ⟨cm,L,hL,t⟩ := u.bounds
    exact Localization.from_leaf hs al au bl bu cm hL t
  have d : Localization.Data a b ν := chosen hf m
    ((Borel.localization loc ν j hf c).imp (A ν hf) (A _ (reflect_feasible hf)))
  have d' := trim l E d
  have hi : 0 < initial ξ := lt_of_lt_of_le (by norm_num) d'.low
  let s : Borel.Setting := ⟨ξ,i,e.support,hi,a,b,f,w,p,S,R⟩
  have L : Stationary.mass a f ≤ ξ.real (Icc 0 1) + 40*(1-r) :=
    s.compare T blocks d' al au bl bu e
  rw [Q]
  linarith only [M,L,n]

end Ruler170.Bands

#print axioms Ruler170.Bands.Guard.bound
