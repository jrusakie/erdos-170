module

public import Ruler170.TreeCalculus
public import Ruler170.TreeReceipt

/-!
# Two proof trees suffice for localization

A test of the premise does not require the construction of any measures.
We give both the implication to the earlier small-support criterion and
a proof of localization independent of quadrature or a bound on the schedule.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Branches.Trees
open Ruler170.Borel Harmonic Bernstein

open SparseRulers Reduction Ruler170.Localization

def leftHalf := down (left 0.1) 0.5
def rightHalf := down (right 0.1) 0.5
def start := Fact.arc (freq/2) (-π/2) (π/2)
def alternative : Alternatives := [[leftHalf],[rightHalf]]

structure Proofs (p : Schedule) : Prop where
  orient : Derives p [start] alternative
  localize : Derives p [leftHalf] requested

def Programs : Prop := ∃ p, Proofs p

variable {p : Schedule} {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem Proofs.outputs (h : Proofs p) (m : Frame p μ ν) (X : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    (Y : ∀ᵐ y ∂ν, y ∈ Icc (0:ℝ) 1) : Outputs μ ν := by
  have L : leftHalf.Holds μ ν ↔ LeftMass μ := by
    rw [leftHalf,down_iff,left_eval]; rfl
  have R : rightHalf.Holds μ ν ↔ RightMass μ := by
    rw [rightHalf,down_iff,right_eval]; rfl
  constructor
  · rintro ⟨x,⟨a,b⟩,t⟩
    have H : start.Holds μ ν := ⟨x,t,abs_le.mpr ⟨by linarith, by linarith⟩⟩
    obtain ⟨Γ,f,u⟩ := h.orient.sound m X Y ((cons μ ν).mpr ⟨H,nil μ ν⟩)
    simp only [alternative,List.mem_cons,List.not_mem_nil,or_false] at f
    rcases f with rfl|rfl
    · exact Or.inl (L.mp ((cons μ ν).mp u).1)
    exact Or.inr (R.mp ((cons μ ν).mp u).1)
  intro k
  have c : μ.real univ ≤ 2 := le_of_sq_le_sq (m.cap.trans (by norm_num)) (by norm_num)
  have E := h.localize.sound m X Y ((cons μ ν).mpr ⟨L.mpr k,nil μ ν⟩)
  rw [requested_eq] at E
  exact result μ ν (read_all μ ν c E)

theorem Proofs.checks (h : Proofs p) : Checks p :=
  fun _ _ _ _ a b m ↦ h.outputs m a.carries b.carries

theorem Proofs.certificate (h : Proofs p) (cap : p.tests.card ≤ 1061) :
    Certificate := ⟨p,cap,h.checks⟩

theorem Programs.consequences (k : Programs) (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) :
    (NonpositivePhase μ → LeftMass μ ∨ LeftMass (reflect μ)) ∧ (LeftMass μ → Located μ) := by
  obtain ⟨p,h⟩ := k
  obtain ⟨a,b⟩ := h.outputs (frame p hf hc) (mem_ae_iff.mpr hf.1) (supported hf)
  rw [← exchange]
  refine ⟨a,fun e ↦ ?_⟩
  have q := b e
  rw [Coordinates,even hf (by norm_num : (0:ℝ) < 0.16),
    even hf (by norm_num : (0:ℝ) < 0.20),even hf (by norm_num : (0:ℝ) < 0.40)] at q
  exact q

theorem Programs.locate (k : Programs) (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) :
    Located μ ∨ Located (reflect μ) := by
  have L := k.consequences hf hc
  have R := k.consequences (reflect_feasible hf) (by rw [mass_reflect]; exact hc)
  rw [involution] at R
  rcases orientation μ (freq/2) with t|t
  · exact (L.1 t).imp L.2 R.2
  exact (R.1 t).symm.imp L.2 R.2

end Ruler170.Branches.Trees
#print axioms Ruler170.Branches.Trees.Programs.locate
