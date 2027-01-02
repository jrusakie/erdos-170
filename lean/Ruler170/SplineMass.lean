module

public import Ruler170.SplineCore

/-! Umbral de 0,58 para el lado elegido, sin suponer ningún sector angular. -/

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
theorem elevate58 : Above μ 5800 := by
  rcases tone18 hf hc hL with w|e
  · rcases w.split (t := 2600) (by decide) (by decide) with a|b
    · exact high22 hf hc hL a
    exact high26 hf hc hL b
  rcases e.split (t := 3500) (by decide) (by decide) with a|b
  · exact high32 hf hc hL a
  exact high35 hf hc hL b

include hf hc hL in
theorem second_raise : 0.58 < μ.real (Ico 0 0.1) := by
  have h := elevate58 hf hc hL
  norm_num [Above] at h
  linarith only [h]

include hf hc in
theorem endpoint58 : 0.58 < μ.real (Ico 0 0.1) ∨ 0.58 < μ.real (Ioc 0.9 1) := by
  rcases RootArc.endpoint hf hc with l|r
  · exact .inl (second_raise hf hc l)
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
  have h := second_raise (reflect_feasible hf) cut lr
  rw [reflect,measureReal_def,Measure.map_apply (by fun_prop) measurableSet_Ico,er] at h
  exact .inr h

theorem after58 (k : ∀ ν : Measure ℝ, IsFiniteMeasure ν → Feasible ν →
    (ν.real (Icc 0 1))^2 ≤ 2.43677664 → 0.58 < ν.real (Ico 0 0.1) →
    Ruler170.Localization.Reached ν) : Ruler170.Localization.AfterLeft := by
  intro ν i f h l
  exact k ν i f h (second_raise f h l)

end Extra
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace.Extra
#check @second_raise
#check @endpoint58
#check @after58
#print axioms second_raise
#print axioms endpoint58
#print axioms after58
