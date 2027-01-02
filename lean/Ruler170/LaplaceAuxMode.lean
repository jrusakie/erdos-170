module

public import Ruler170.LaplaceJoint

/-! Coste de un modo firmado con independencia de la banda elegida. -/

@[expose] public section
open Real MeasureTheory Set
namespace Ruler170.Harmonic.Laplace
open Ruler170.Borel Ruler170.Branches Ruler170.Branches.Trees Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Even Ruler170.Branches.Trees.CosInt SparseRulers

namespace Extra

def leftColumn (T : ℕ → Column) (m : Mode) : Panel :=
  flatPanel ((Word.const (-(bendCost m.K + m.fee₁))).sub (Mode.primaryCode T m))

def rightColumn (T : ℕ → Column) (m : Mode) : Panel :=
  flatPanel ((Word.const (-(bendCost m.J + m.fee₂))).sub (Mode.secondaryCode T m))

noncomputable section

variable {m : Mode} (k : m.s.k ≤ 40) (b : m.x^2 + m.y^2 ≤ (m.z:ℤ)^2)

-- Misma amplitud que en Mode.primary_bend, sin exigir un precio previo.
include b in
theorem curve : Bend (fun x ↦ -m.primary x) (slopeCost m.K) := by
  let z := √((m.x:ℝ)^2 + (m.y:ℝ)^2)
  have z0 : 0 ≤ z := sqrt_nonneg _
  have z1 : z ≤ m.z := sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast b⟩
  obtain ⟨φ,_,a,r⟩ := polar m.x m.y
  have eq : (fun x ↦ -m.primary x) =
      fun x ↦ -z * cos (angle m.s.k*(x-1/2)+ -φ) := by
    funext x
    unfold Mode.primary planar Harmonic.c Harmonic.d
    rw [← sub_eq_add_neg,cos_sub]
    change (m.x:ℝ) = z*cos φ at a
    change (m.y:ℝ) = z*sin φ at r
    rw [a,r]
    ring
  rw [eq]
  apply ((Bend.cosine (-z)).affine (angle m.s.k) (1/2) (-φ)).mono
  rw [abs_neg,abs_of_nonneg z0]
  apply (mul_le_mul z1 (tone_square m.s.k) (sq_nonneg _) (by positivity)).trans_eq
  unfold slopeCost Mode.K
  push_cast
  ring

include k in
theorem sample {j : ℕ} (h : j ≤ 200) :
    (S:ℝ)*m.primary (tick j) ≤ (m.one j:ℝ)+m.fee₁ ∧
    (S:ℝ)*m.secondary (tick j) ≤ (m.two j:ℝ)+m.fee₂ := by
  have C := upper_sample (co_error k h) m.x
  have D := upper_sample (w := 2*(tol:ℤ)) (by simpa using si_error k h :
    |(si m.s.k j:ℝ)-(S:ℝ)*Harmonic.d (angle m.s.k) (tick j)| ≤ ((2*(tol:ℤ):ℤ):ℝ)) m.y
  have F := upper_sample (flat_error k h) m.c
  unfold Mode.primary Mode.secondary planar axial Mode.one Mode.two Mode.fee₁ Mode.fee₂
  push_cast at C D F ⊢
  constructor
  · linarith only [C,D]
  exact F

variable {T : ℕ → Column} (a : ready T)
include a k

include b in
theorem primary_minor : Minor (leftColumn T m) (fun x ↦ -m.primary x) := by
  apply Minor.of_nodes (l := fun j ↦ -(bendCost m.K + m.fee₁) - m.one j)
    (cost_of_bend (curve b))
  · exact (Word.rep_const _).sub (((a.cosine k).scale m.x).add ((a.sine k).scale m.y))
  intro j hj
  rw [Int.cast_sub,Int.cast_neg,Int.cast_add,bend_cost]
  linarith only [(sample k hj).1]

theorem secondary_minor : Minor (rightColumn T m) (fun x ↦ -m.secondary x) := by
  apply Minor.of_nodes (l := fun j ↦ -(bendCost m.J + m.fee₂) - m.two j)
    (cost_of_bend m.secondary_bend)
  · exact (Word.rep_const _).sub ((a.score k).scale m.c)
  intro j hj
  rw [Int.cast_sub,Int.cast_neg,Int.cast_add,bend_cost]
  linarith only [(sample k hj).2]

include b in
theorem joint {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    {Γ : Context} (ctx : Assumptions μ (fold μ) Γ)
    (o : Offer chart Γ m.primary m.secondary m.bid) :
    Joint μ (leftColumn T m) (rightColumn T m) (-(m.bid:ℝ)) :=
  Joint.of_offer hf hc ctx (f := vector (angle m.s.k) m.x m.y)
    (g := (m.c:ℝ) • Trees.wave (angle m.s.k)) o (primary_minor k b a) (secondary_minor k a)

end
end Extra
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#check @Extra.joint
#print axioms Extra.primary_minor
#print axioms Extra.secondary_minor
#print axioms Extra.joint
