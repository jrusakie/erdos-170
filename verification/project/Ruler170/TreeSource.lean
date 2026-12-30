module

public import Ruler170.TreeFacts

/-!
# The ten classes of admissible linear inequalities

An index in the schedule is not by itself permission to use a cone or
arch. The requisite window bound must already be in the context.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Branches.Trees
open Ruler170.Borel Harmonic Bernstein

def ConeReady (r : Cone) : Prop :=
  0 < r.t ∧ r.t ≤ 1 ∧ 0 ≤ r.u ∧ r.u < r.v ∧ r.t+r.v ≤ 1 ∧
  0 ≤ r.χ ∧ r.χ*(r.t+r.v-r.u+r.B/2) ≤ r.t

def LobeReady (r : Lobe) : Prop := Arch r.w r.g r.a r.z ∧ 0 ≤ r.A

def ConeBudget (r : Cone) := wasteUp (closed (1-r.t-r.v) 1) r.B

def Direction (p : Schedule) (Γ : Context) (t l h θ D : ℝ) : Prop :=
  t ∈ p.freqs ∧ 0 ≤ l ∧ 0 < h ∧ Fact.band t l h ∈ Γ ∧ Fact.arc t θ D ∈ Γ ∧ D ≤ π/2

inductive Source (p : Schedule) (Γ : Context) : Test → Test → ℝ → Prop
  | old {f g b} (h : Fact.row f g b ∈ Γ) : Source p Γ f g b
  | mass : Source p Γ ((1.56027794204+1.5610178219:ℝ) • massOne) (-massOne)
      (2+1.56027794204*1.5610178219)
  | cap : Source p Γ 0 (-massOne) (-0.43677664)
  | tangent (q : ℝ) : Source p Γ ((2*q) • massOne) massOne (-2-q^2)
  | disk {t : ℝ} (f : t ∈ p.freqs) (x y : ℝ) :
      Source p Γ ((2:ℝ) • vector t x y) (wave t) (-box t-(x^2+y^2))
  | chord {t l h θ D} (d : Direction p Γ t l h θ D) :
      Source p Γ (along t θ) ((-Harmonic.scale l h * cos D) • wave t)
        (cos D * (center l h + Harmonic.scale l h * box t))
  | upper {t l h θ D} (d : Direction p Γ t l h θ D) :
      Source p Γ (sin D • along t θ + cos D • across t θ) 0 0
  | lower {t l h θ D} (d : Direction p Γ t l h θ D) :
      Source p Γ (sin D • along t θ - cos D • across t θ) 0 0
  | ends {t u v : ℝ} (e : t ∈ p.ends) (a : 0 < t) (b : t ≤ 1)
      (hu : 0 ≤ u) (hv : 0 ≤ v) :
      Source p Γ (u • left t + v • right t) 0 (2*√(u*v*t))
  | leftCone {r} (c : r ∈ p.cones) (e : ConeReady r) (z : ConeBudget r ∈ Γ) :
      Source p Γ (left r.t - r.χ • closed r.u r.v) 0 0
  | rightCone {r} (c : r ∈ p.cones) (e : ConeReady r) (z : ConeBudget r ∈ Γ) :
      Source p Γ (right r.t - r.χ • closed (1-r.v) (1-r.u)) 0 0
  | arch {r} (a : r ∈ p.arches) (e : LobeReady r) (z : down (left r.a) r.A ∈ Γ) :
      Source p Γ ((-amplitude r.w r.a r.A) • r.test) ((1/2:ℝ) • r.roof)
        (-price r.w r.g r.a r.z)
  | zeroLeft (t : ℝ) : Source p Γ (left t) 0 0
  | zeroRight (t : ℝ) : Source p Γ (right t) 0 0

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {p : Schedule}
  {Γ : Context} (m : Frame p μ ν) (H : Assumptions μ ν Γ)

include m H in
theorem cone {r : Cone} (c : r ∈ p.cones) (e : ConeReady r) (z : ConeBudget r ∈ Γ) :
    r.χ*μ.real (Icc r.u r.v) ≤ μ.real (Ico 0 r.t) ∧
    r.χ*μ.real (Icc (1-r.v) (1-r.u)) ≤ μ.real (Ioc (1-r.t) 1) := by
  obtain ⟨a,b,c₁,d,e,f,g⟩ := e
  have B := (waste_iff μ ν _ _).mp (H _ z)
  rw [closed_eval] at B
  exact m.cone r c a b c₁ d e B f g

theorem direction {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (m : Frame p μ ν) (H : Assumptions μ ν Γ) {t l h θ D} (d : Direction p Γ t l h θ D) :
    cos D * (center l h + Harmonic.scale l h * box t) ≤
      project μ t θ - Harmonic.scale l h * cos D * (∫ x, score t x ∂ν) ∧
    0 ≤ sin D * project μ t θ + cos D * normal μ t θ ∧
    0 ≤ sin D * project μ t θ - cos D * normal μ t θ := by
  obtain ⟨f,a,b,c,d,e⟩ := d
  exact (m.tone t f).cuts a b (H _ c) (H _ d) e

include m H in
theorem Source.sound {f g b} (s : Source p Γ f g b) :
    b ≤ action μ f + action ν g := by
  cases s with
  | old h => exact H _ h
  | mass =>
    rw [map_smul,map_neg,smul_eq_mul,massOne_eval,massOne_eval,← sub_eq_add_neg]
    exact m.mass.2.2.1
  | cap => simpa only [map_zero,map_neg,massOne_eval,zero_add,neg_le_neg_iff] using m.mass.2.1
  | tangent q =>
    rw [map_smul,smul_eq_mul,massOne_eval,massOne_eval]
    exact m.mass.2.2.2 q
  | disk h x y =>
    rw [map_smul,smul_eq_mul,vector_eval,wave_eval]
    conv_rhs => rw [add_comm]
    exact (m.tone _ h).disk x y
  | chord d =>
    rw [map_smul,smul_eq_mul,along_eval,wave_eval,neg_mul,neg_mul,← sub_eq_add_neg]
    exact (direction m H d).1
  | upper d =>
    rw [map_zero,add_zero,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,along_eval,across_eval]
    exact (direction m H d).2.1
  | lower d =>
    rw [map_zero,add_zero,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,along_eval,across_eval]
    exact (direction m H d).2.2
  | ends e a b hu hv =>
    rw [map_zero,add_zero,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,left_eval,right_eval]
    exact (m.endPoint _ e).weighted a b hu hv
  | leftCone c e z =>
    rw [map_zero,add_zero,map_sub,map_smul,smul_eq_mul,left_eval,closed_eval,sub_nonneg]
    exact (cone m H c e z).1
  | rightCone c e z =>
    rw [map_zero,add_zero,map_sub,map_smul,smul_eq_mul,right_eval,closed_eval,sub_nonneg]
    exact (cone m H c e z).2
  | arch a e z =>
    have A := (down_iff μ ν _ _).mp (H _ z)
    rw [left_eval] at A
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,one_div,inv_mul_eq_div]
    exact m.lobe _ a e.1 e.2 A
  | zeroLeft t => rw [map_zero,add_zero,left_eval]; exact measureReal_nonneg
  | zeroRight t => rw [map_zero,add_zero,right_eval]; exact measureReal_nonneg

end Ruler170.Branches.Trees
#print axioms Ruler170.Branches.Trees.Source.sound
