module

public import Ruler170.SpillWide

/-! Los precios estáticos que quedan después de cerrar la franja lejana. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes

variable {k : Tilt} {u : Front} {A : Axes} {Z : Test}

def FixedCosts (p : Profiles k) : Prop :=
  Edges fun a ↦ BaseBound (basis a) p ∧ Close (basis a) p

theorem fixed_costs {p : Profiles k} (d : Domain (exactSource A Z) u)
    (h : FixedCosts p) (e : Edges fun a ↦ LawBound (atBeta u a) p) : Low u p ∧ Close u p := by
  obtain ⟨x,hx,r⟩ := split_beta d.limits
  simp only [FixedCosts,Edges,basis_eq d] at h
  exact ⟨Low.blend_of hx r (low_of_separate (atBeta u _) p h.1.1 e.1)
    (low_of_separate (atBeta u _) p h.2.1 e.2),Close.blend_of hx r h.1.2 h.2.2⟩

theorem high_of_close {p : Profiles k} (d : Domain (exactSource A Z) u)
    (ev : p.Even) (L : Light k) (v : Close u p) :
    ∀ t ∈ Icc u.b 1, Point u p chosen t := by
  intro t ht
  rcases lt_or_ge t 0.30 with l|l
  · exact Reduced.point d ht (Close.near p d L v ⟨ht.1,l⟩)
  exact Wide.point d p ev L ⟨l,ht.2⟩

theorem compact_checks {p : Profiles k} (d : Domain (exactSource A Z) u)
    (ev : p.Even) (L : Light k) (h : FixedCosts p)
    (env : ∀ t ∈ Ioo (0:ℝ) u.b, Translation.Enclosure (fee u.V) t (u.gapValue k t))
    (e : Edges fun a ↦ LawBound (atBeta u a) p) : Checks u p chosen :=
  let v := fixed_costs d h e
  ⟨env,v.1,high_of_close d ev L v.2⟩

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @fixed_costs
#check @high_of_close
#check @compact_checks
#print axioms fixed_costs
#print axioms high_of_close
#print axioms compact_checks
