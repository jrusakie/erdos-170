module

public import Ruler170.SplineBottom26

/-! Conservar la fase al usar cuerdas con un extremo común. -/

@[expose] public section
open Real MeasureTheory Set
namespace Ruler170.Harmonic.Laplace
open Ruler170.Borel Ruler170.Branches Ruler170.Branches.Trees Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Even Ruler170.Branches.Trees.CosInt SparseRulers

namespace Extra
variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem InArc.enlarge {k l h a b : ℕ} (e : InArc μ ⟨k,l,h⟩) (z : l ≤ h)
    (r : a ≤ l) (t : h ≤ b) : InArc μ ⟨k,a,b⟩ := by
  obtain ⟨x,p,m⟩ := e
  obtain ⟨i,j⟩ := (Slice.contains (s := ⟨k,l,h⟩) z).mp m
  have g : (a:ℝ) ≤ l := by exact_mod_cast r
  have q : (h:ℝ) ≤ b := by exact_mod_cast t
  exact ⟨x,p,(Slice.contains (s := ⟨k,a,b⟩) (r.trans (z.trans t))).mpr
    ⟨by linarith only [g,i],by linarith only [q,j]⟩⟩

theorem retain {k a b l h : ℕ} (e : InArc μ ⟨k,a,b⟩)
    (z : a ≤ l ∧ l ≤ h ∧ h ≤ b)
    (f : InArc μ ⟨k,a,l⟩ → Spline.Ledger.Before μ 0 0)
    (g : InArc μ ⟨k,h,b⟩ → Spline.Ledger.Before μ 0 0) : InArc μ ⟨k,l,h⟩ := by
  rcases e.split (t := l) z.1 (z.2.1.trans z.2.2) with p|p
  · exact (empty_before (f p)).elim
  rcases p.split (t := h) z.2.1 z.2.2 with q|q
  · exact q
  exact (empty_before (g q)).elim

theorem central30 (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    (hL : LeftMass μ) (z : Land μ ⟨18,2600,3200⟩) : InArc μ ⟨30,2023,3523⟩ :=
  retain (circle μ 30) (by decide)
    (fun p ↦ bottom26 hf hc hL p z) (fun p ↦ top26 hf hc hL p z)

end Extra
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace.Extra
#check @central30
#print axioms InArc.enlarge
#print axioms retain
#print axioms central30
