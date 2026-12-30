module

public import Ruler170.Readout
public import Ruler170.Arches
public import Ruler170.Cones
public import Ruler170.Sectors

/-!
# A finite list of tests for two positive weighted point sets

The input lists contain no competitor and are chosen once for the proof.
No convolution inequality occurs in the resulting finite relaxation.
-/

@[expose] public section
open Real MeasureTheory Measure Filter Set
open scoped Classical
noncomputable section

namespace Ruler170.Branches
open Ruler170.Borel Harmonic SparseRulers

structure Cone where
  t : ℝ
  u : ℝ
  v : ℝ
  χ : ℝ
  B : ℝ

structure Lobe where
  w : ℝ
  g : ℝ
  a : ℝ
  z : ℝ
  A : ℝ

structure Schedule where
  tones : Finset ℝ
  ends : Finset ℝ
  cones : Finset Cone
  arches : Finset Lobe

def harmonics (t : ℝ) : Finset Test :=
  {⟨c t,good_c t⟩,⟨d t,good_d t⟩,⟨score t,good_score t⟩}

def corners (t : ℝ) : Finset Test := {left t,right t}

def Cone.tests (r : Cone) : Finset Test :=
  {left r.t,right r.t,closed r.u r.v,closed (1-r.v) (1-r.u),closed (1-r.t-r.v) 1}

def Lobe.test (r : Lobe) : Test := ⟨_,arch_good r.w r.g r.z⟩
def Lobe.roof (r : Lobe) : Test := ⟨_,sharp_good r.w r.g r.a r.z⟩
def Lobe.tests (r : Lobe) : Finset Test := {left r.a,r.test,r.roof}

def Schedule.freqs (p : Schedule) := insert (freq/2) p.tones

def Schedule.tests (p : Schedule) : Finset Test :=
  readout ∪ ((p.freqs.biUnion harmonics ∪ p.ends.biUnion corners) ∪
    (p.cones.biUnion Cone.tests ∪ p.arches.biUnion Lobe.tests))

def Tone (t : ℝ) (μ ν : Measure ℝ) :=
  power μ t = box t + (∫ x, score t x ∂ν) ∧
  (0 < t → power μ t ∈ Icc (base t) (cap t))

def End (t : ℝ) (μ : Measure ℝ) :=
  0 < t → t ≤ 1 → t ≤ μ.real (Ico 0 t)*μ.real (Ioc (1-t) 1)

def Cone.Holds (r : Cone) (μ ν : Measure ℝ) :=
  0 < r.t → r.t ≤ 1 → 0 ≤ r.u → r.u < r.v → r.t+r.v ≤ 1 →
  ν.real (Icc (1-r.t-r.v) 1) ≤ r.B → 0 ≤ r.χ → r.χ*(r.t+r.v-r.u+r.B/2) ≤ r.t →
  r.χ*μ.real (Icc r.u r.v) ≤ μ.real (Ico 0 r.t) ∧
  r.χ*μ.real (Icc (1-r.v) (1-r.u)) ≤ μ.real (Ioc (1-r.t) 1)

def Lobe.Holds (r : Lobe) (μ ν : Measure ℝ) :=
  Arch r.w r.g r.a r.z → 0 ≤ r.A → r.A ≤ μ.real (Ico 0 r.a) →
  -price r.w r.g r.a r.z ≤
    -amplitude r.w r.a r.A * (∫ y, r.test.val y ∂μ) + (∫ t, r.roof.val t ∂ν)/2

structure Frame (p : Schedule) (μ ν : Measure ℝ) : Prop where
  range : 1.56027794204 ≤ μ.real univ
  cap : (μ.real univ)^2 ≤ 2.43677664
  total : (μ.real univ)^2 = 2+ν.real univ
  tone : ∀ t ∈ p.freqs, Tone t μ ν
  endPoint : ∀ t ∈ p.ends, End t μ
  cone : ∀ r ∈ p.cones, r.Holds μ ν
  lobe : ∀ r ∈ p.arches, r.Holds μ ν

theorem frame (p : Schedule) {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hu : (μ.real (Icc 0 1))^2 ≤ 2.43677664) : Frame p μ (fold μ) := by
  have E := recenter (mem_ae_iff.mpr hf.1)
  refine ⟨E.symm ▸ (mass_bounds hf hu).1,by rw [E]; exact hu,by rw [E]; exact total hf,
    fun t _ ↦ ⟨exact_power hf t,roots hf hu⟩,fun _ _ ↦ ends hf,?_,?_⟩
  · intro r _
    exact fun a b c d e f g h ↦ cones hf a b c d e f g h
  intro r _ h l u
  exact h.inequality hf hu l (u.trans (measureReal_mono Ico_subset_Icc_self))

end Ruler170.Branches
#print axioms Ruler170.Branches.frame
