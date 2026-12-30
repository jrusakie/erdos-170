module

public import Ruler170.Probes

/-! # Transport of all twelve terminal rows by agreement on finite probes -/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Branches
open Ruler170.Borel Windows Reduction Ruler170.Localization

theorem read {μ μ' ν ν' : Measure ℝ} (p : EquivOn readout μ μ') (q : EquivOn readout ν ν')
    (h : Coordinates μ' ν') : Coordinates μ ν := by
  obtain ⟨u,L,hL,V⟩ := h
  have E := window_eq p
  have F := window_eq q
  simp only [fixed,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] at E F
  obtain ⟨w15,w20,w25,w30,w35,w40,g16,g18,g20,w60,w80,w100,w120,w140,
    t16,t18,t20,t22,_,_,_⟩ := E
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,s16,s20,s40⟩ := F
  refine ⟨?_,L,hL,?_⟩
  · constructor
    · rw [cluster_eq p]; exact u.upper
    · rw [first_eq p]; exact u.moment
    · rw [w15,cluster_eq p]; exact u.w15
    · rw [w20,cluster_eq p]; exact u.w20
    · rw [w25,cluster_eq p]; exact u.w25
    · rw [w30,cluster_eq p]; exact u.w30
    · rw [w35,cluster_eq p]; exact u.w35
    · rw [w40,cluster_eq p]; exact u.w40
    · rw [g16]; exact u.g16
    · rw [g18]; exact u.g18
    · rw [g20]; exact u.g20
    · rw [w60]; exact u.w60
    · rw [w80]; exact u.w80
    · rw [w100]; exact u.w100
    · rw [w120]; exact u.w120
    · rw [w140]; exact u.w140
    · rw [s16]; exact u.s16
    · rw [s20]; exact u.s20
    · rw [s40]; exact u.s40
  constructor
  · rw [cluster_eq p]; exact V.low
  · rw [second_eq p L hL]; exact V.sq
  · rw [first_eq p]; exact V.fst
  · rw [w30]; exact V.f30
  · rw [g16]; exact V.g16
  · rw [g18]; exact V.g18
  · rw [t16]; exact V.top
  · rw [t18,t16]; exact V.l18
  · rw [t20,t16]; exact V.l20
  · rw [t18,t16]; exact V.u18
  · rw [t20,t16]; exact V.u20
  · rw [t22,t16]; exact V.u22
  · rw [s16]; exact V.e16
  rw [s20]
  exact V.e20

end Ruler170.Branches
#print axioms Ruler170.Branches.read
