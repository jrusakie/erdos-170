module

public import Ruler170.Transport

/-!
# Reduction to finite point sets, with a choice of orientation

The first tree has an initial sign restriction. Its two outcomes let
us orient the first window. From then on the orientation stays fixed.
-/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Branches
open SparseRulers Harmonic Reduction Ruler170.Localization

def NonpositivePhase (μ : Measure ℝ) := ∃ θ ∈ Icc (-π) 0, phase μ (freq/2) θ
def LeftMass (μ : Measure ℝ) := 0.5 ≤ μ.real (Ico 0 0.1)
def RightMass (μ : Measure ℝ) := 0.5 ≤ μ.real (Ioc (1-0.1) 1)

/-- The only two outputs of the finite calculation that the proof uses. -/
def Outputs (μ ν : Measure ℝ) :=
  (NonpositivePhase μ → LeftMass μ ∨ RightMass μ) ∧ (LeftMass μ → Coordinates μ ν)

def Checks (p : Schedule) : Prop :=
  ∀ μ ν : Measure ℝ, IsFiniteMeasure μ → IsFiniteMeasure ν →
  Quadrature.Small 1062 μ → Quadrature.Small 1062 ν →
  Frame p μ ν → Outputs μ ν

/-- All data of the schedule are chosen before the two weighted sets.
They are independent of any proposed solution of the profile equations. -/
def Certificate : Prop := ∃ p : Schedule, p.tests.card ≤ 1061 ∧ Checks p

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem fit {p : Schedule} (b : p.tests.card ≤ 1061) {σ₁ : Measure ℝ}
    (a : Quadrature.Small (p.tests.card+1) σ₁) : Quadrature.Small 1062 σ₁ := by
  obtain ⟨ι,i,x,w,h,g,s⟩ := a
  exact ⟨ι,i,x,w,by omega,g,s⟩

theorem extend {p : Schedule} (cap : p.tests.card ≤ 1061) (k : Checks p) (e : ∀ᵐ x ∂μ, x ∈ Icc 0 1)
    (d : ∀ᵐ t ∂ν, t ∈ Icc 0 1) (f : Frame p μ ν) : Outputs μ ν := by
  obtain ⟨σ,i,a,u⟩ := compress p e
  obtain ⟨τ,j,b,v⟩ := compress p d
  obtain ⟨L,R⟩ := k _ _ i j (fit cap a) (fit cap b) (carry u v f)
  obtain ⟨w,z⟩ := ends_eq u.fixed
  constructor
  · rintro ⟨θ,t,g⟩
    rw [LeftMass,RightMass,w,z]
    exact L ⟨θ,t,u.phase0 g⟩
  intro H
  exact read u.fixed v.fixed (R (by rw [LeftMass,← w]; exact H))

theorem exchange (μ : Measure ℝ) : RightMass μ ↔ LeftMass (reflect μ) := by
  have E : (fun x : ℝ ↦ 1-x) ⁻¹' Ico 0 0.1 = Ioc (1-0.1) 1 := by
    ext x
    simp only [mem_preimage,mem_Ico,mem_Ioc]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  rw [LeftMass,reflect,measureReal_def,map_apply (by fun_prop) measurableSet_Ico,E]
  rfl

theorem consequences (k : Certificate) (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) :
    (NonpositivePhase μ → LeftMass μ ∨ LeftMass (reflect μ)) ∧ (LeftMass μ → Located μ) := by
  obtain ⟨p,count,h⟩ := k
  obtain ⟨a,b⟩ := extend count h (mem_ae_iff.mpr hf.1) (supported hf) (frame p hf hc)
  rw [← exchange]
  refine ⟨a,fun e ↦ ?_⟩
  have q := b e
  rw [Coordinates,even hf (by norm_num : (0:ℝ) < 0.16),
    even hf (by norm_num : (0:ℝ) < 0.20),even hf (by norm_num : (0:ℝ) < 0.40)] at q
  exact q

theorem locate (k : Certificate) (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) :
    Located μ ∨ Located (reflect μ) := by
  have L := consequences k hf hc
  have R := consequences k (reflect_feasible hf) (by rw [mass_reflect]; exact hc)
  rw [involution] at R
  rcases orientation μ (freq/2) with t|t
  · exact (L.1 t).imp L.2 R.2
  exact (R.1 t).symm.imp L.2 R.2

end Ruler170.Branches
#print axioms Ruler170.Branches.locate
