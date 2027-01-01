module

public import Ruler170.RigidFocus
public import Ruler170.RigidTail
public import Ruler170.FocusSelection

/-! La clasificación no interviene en la demostración del valor.
Sólo se usa aquí el certificado de localización sin átomos prescritos. -/

@[expose] public section
open Real MeasureTheory Set
noncomputable section

namespace Ruler170.Focus.Lite
open SparseRulers Branches Borel Reduction Localization.Drift Exact

theorem Closed.rigid (proof : Closed initPage) {a b : ℝ} {h w : ℝ → ℝ}
    (S : Stationary.Solution a b h w) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (p : Placed μ) : μ = Profile.measure a h := by
  have t := (proof.locate p).bounds p.feasible p.cut S
  have hi : 0 < initial μ := lt_of_lt_of_le (by norm_num) t.low
  obtain ⟨f,V⟩ := (Enclose.verified_residuals.narrow.toTables.variation S.1).exists
  let s : Setting := ⟨μ,inferInstance,p.feasible.1,hi,a,b,h,w,f,S,V⟩
  have v := Short.solution_mass S
  exact Affine.Spill.Reserve.rigid_tail s ⟨p.feasible,p.cut⟩ t (p.mass.trans v.symm)

end Ruler170.Focus.Lite

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.Stationary Ruler170.Focus.Lite
open Ruler170.Branches Ruler170.Borel Ruler170.Reduction SparseRulers

theorem erdos170.equality_from_cover (p : Closed initPage) {a b : ℝ} {h w : ℝ → ℝ}
    (s : Solution a b h w) {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ) :
    μ.real (Icc 0 1) = Short.answer ↔
      μ = Profile.measure a h ∨ μ = reflect (Profile.measure a h) := by
  have m := Short.solution_mass s
  constructor
  · intro hm
    have hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664 := by
      rw [hm]
      exact Short.square_cut.le
    rcases Trees.RootArc.endpoint hf hc with l|r
    · exact .inl (p.rigid s ⟨hf,hm,hc,l⟩)
    have z : LeftMass (reflect μ) := by
      apply (exchange μ).mp
      rwa [RightMass,show (1:ℝ)-0.1 = 0.9 by norm_num]
    have a' : reflect μ = Profile.measure a h :=
      p.rigid s ⟨reflect_feasible hf,(mass_reflect μ).trans hm,by rwa [mass_reflect],z⟩
    exact .inr ((involution μ).symm.trans (congrArg reflect a'))
  rintro (e|e)
  · rw [e,s.1.profile.mass]
    exact m
  rw [e,mass_reflect,s.1.profile.mass]
  exact m

#check @erdos170.equality_from_cover
#print axioms erdos170.equality_from_cover
end Erdos170
