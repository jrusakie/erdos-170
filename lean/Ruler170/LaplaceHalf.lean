module

public import Ruler170.LaplaceEnd27

/-! Mejora uniforme de la primera ventana tras la orientación. -/

@[expose] public section
open Real MeasureTheory Set
namespace Ruler170.Harmonic.Laplace
open Ruler170.Borel Ruler170.Branches Ruler170.Branches.Trees Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Even Ruler170.Branches.Trees.CosInt SparseRulers

namespace Extra
open Ruler170.Reduction
variable {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
  (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) (hL : LeftMass μ)

include hf hc hL in
theorem elevate : Above μ 5500 := by
  rcases tone18 hf hc hL with w|e
  · rcases w.split (t := 2600) (by decide) (by decide) with a|b
    · exact end22 hf hc hL a
    rcases b.split (t := 2700) (by decide) (by decide) with a|c
    · have h := between26 hf hc hL a
      norm_num [Above] at h ⊢
      linarith only [h]
    exact end27 hf hc hL c
  rcases e.split (t := 3500) (by decide) (by decide) with a|b
  · exact end32 hf hc hL a
  exact end35 hf hc hL b

include hf hc hL in
theorem first_raise : 0.55 < μ.real (Ico 0 0.1) := by
  have h := elevate hf hc hL
  norm_num [Above] at h
  linarith only [h]

include hf hc in
theorem endpoint55 : 0.55 < μ.real (Ico 0 0.1) ∨ 0.55 < μ.real (Ioc 0.9 1) := by
  rcases RootArc.endpoint hf hc with l|r
  · exact .inl (first_raise hf hc l)
  have cut : ((reflect μ).real (Icc 0 1))^2 ≤ 2.43677664 := by
    rw [mass_reflect]
    exact hc
  have lr : LeftMass (reflect μ) := (exchange μ).mp (by
    rw [RightMass,show (1:ℝ)-0.1 = 0.9 by norm_num]
    exact r)
  have er : (fun x : ℝ ↦ 1-x) ⁻¹' Ico 0 0.1 = Ioc 0.9 1 := by
    ext x
    simp only [mem_preimage,mem_Ico,mem_Ioc]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  have h := first_raise (reflect_feasible hf) cut lr
  rw [reflect,measureReal_def,Measure.map_apply (by fun_prop) measurableSet_Ico,er] at h
  exact .inr h

theorem after55 (k : ∀ ν : Measure ℝ, IsFiniteMeasure ν → Feasible ν →
    (ν.real (Icc 0 1))^2 ≤ 2.43677664 → 0.55 < ν.real (Ico 0 0.1) →
    Ruler170.Localization.Reached ν) : Ruler170.Localization.AfterLeft := by
  intro ν i f h l
  exact k ν i f h (first_raise f h l)

end Extra
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace.Extra
#check @first_raise
#check @endpoint55
#check @after55
#print axioms first_raise
#print axioms endpoint55
#print axioms after55
