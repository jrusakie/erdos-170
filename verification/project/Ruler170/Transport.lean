module

public import Ruler170.Schedule

/-! # Agreement on the scheduled probes preserves every input and output -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
open scoped Classical
noncomputable section

namespace Ruler170.Branches
open Ruler170.Borel Harmonic

structure Same (p : Schedule) (μ ν : Measure ℝ) : Prop where
  mass : μ.real univ = ν.real univ
  probes : EquivOn p.tests μ ν

variable {μ ν μ' ν' : Measure ℝ} {p : Schedule}

namespace Same
variable (e : Same p μ ν)

include e

theorem fixed : EquivOn readout μ ν :=
  e.probes.mono (Finset.subset_union_left)

theorem tone {t : ℝ} (m : t ∈ p.freqs) : EquivOn (harmonics t) μ ν := by
  refine e.probes.mono (fun x hx ↦ ?_)
  exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl
    (Finset.mem_union.mpr (.inl (Finset.mem_biUnion.mpr ⟨t,m,hx⟩))))))

theorem ends {t : ℝ} (m : t ∈ p.ends) : EquivOn (corners t) μ ν := by
  refine e.probes.mono (fun x hx ↦ ?_)
  exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl
    (Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨t,m,hx⟩))))))

theorem cone {r : Cone} (m : r ∈ p.cones) : EquivOn r.tests μ ν := by
  refine e.probes.mono (fun x hx ↦ ?_)
  exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr
    (Finset.mem_union.mpr (.inl (Finset.mem_biUnion.mpr ⟨r,m,hx⟩))))))

theorem lobe {r : Lobe} (m : r ∈ p.arches) : EquivOn r.tests μ ν := by
  refine e.probes.mono (fun x hx ↦ ?_)
  exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr
    (Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨r,m,hx⟩))))))

theorem ri {t : ℝ} (m : t ∈ p.freqs) : re μ t = re ν t ∧ im μ t = im ν t :=
  ⟨e.tone m ⟨_,good_c t⟩ (by simp [harmonics]),e.tone m ⟨_,good_d t⟩ (by simp [harmonics])⟩

theorem phase0 {φ : ℝ} (h : phase μ (freq/2) φ) : phase ν (freq/2) φ := by
  obtain ⟨r,i⟩ := e.ri (show freq/2 ∈ p.freqs by simp [Schedule.freqs])
  rw [phase,← r,← i]
  exact h

end Same

theorem EquivOn.lo {F : Finset Test} (e : EquivOn F μ ν) {a : ℝ} (h : left a ∈ F) :
    μ.real (Ico 0 a) = ν.real (Ico 0 a) := e.mass (m := measurableSet_Ico) h
theorem EquivOn.hi {F : Finset Test} (e : EquivOn F μ ν) {a : ℝ} (h : right a ∈ F) :
    μ.real (Ioc (1-a) 1) = ν.real (Ioc (1-a) 1) := e.mass (m := measurableSet_Ioc) h
theorem EquivOn.mid {F : Finset Test} (e : EquivOn F μ ν) {a b : ℝ} (h : closed a b ∈ F) :
    μ.real (Icc a b) = ν.real (Icc a b) := e.mass (m := measurableSet_Icc) h

theorem carry (u : Same p μ μ') (v : Same p ν ν') (f : Frame p μ ν) : Frame p μ' ν' := by
  refine ⟨by rw [← u.mass]; exact f.range,by rw [← u.mass]; exact f.cap,
    by rw [← u.mass,← v.mass]; exact f.total,?_,?_,?_,?_⟩
  · intro t h
    obtain ⟨A,B⟩ := u.ri h
    have D : (∫ x, score t x ∂ν) = ∫ x, score t x ∂ν' :=
      v.tone h ⟨_,good_score t⟩ (by simp [harmonics])
    have E : power μ t = power μ' t := by unfold power; rw [A,B]
    rw [Tone,← D,← E]
    exact f.tone t h
  · intro t h
    have l := u.ends h
    rw [End,← l.lo (show left t ∈ corners t by simp [corners]),
      ← l.hi (show right t ∈ corners t by simp [corners])]
    exact f.endPoint t h
  · intro r h
    have l := u.cone h
    have k := v.cone h
    rw [Cone.Holds,← l.lo (show left r.t ∈ r.tests by simp [Cone.tests]),
      ← l.hi (show right r.t ∈ r.tests by simp [Cone.tests]),
      ← l.mid (show closed r.u r.v ∈ r.tests by simp [Cone.tests]),
      ← l.mid (show closed (1-r.v) (1-r.u) ∈ r.tests by simp [Cone.tests]),
      ← k.mid (show closed (1-r.t-r.v) 1 ∈ r.tests by simp [Cone.tests])]
    exact f.cone r h
  intro r h
  have l := u.lobe h
  have k := v.lobe h
  rw [Lobe.Holds,← l.lo (show left r.a ∈ r.tests by simp [Lobe.tests]),
    ← l r.test (by simp [Lobe.tests]),← k r.roof (by simp [Lobe.tests])]
  exact f.lobe r h

theorem compress (p : Schedule) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (m : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ Quadrature.Small (p.tests.card+1) ν ∧ Same p μ ν := by
  obtain ⟨ν,i,h,l,r⟩ := Quadrature.atoms m p.tests
  exact ⟨ν,i,h,⟨l,r⟩⟩

end Ruler170.Branches
#print axioms Ruler170.Branches.carry
