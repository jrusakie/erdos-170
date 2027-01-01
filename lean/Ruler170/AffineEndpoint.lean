module

public import Ruler170.AffineResponse

/-!
# At the atom only the response equation and three reference integrals remain
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

namespace AtZero

def bare (b : ℝ) (f g : Test) (x : ℝ) :=
  (√(Borel.weight b x))⁻¹ * f.val x + √(Borel.weight b x) * g.val x

def N₂ (u : Front) :=
  ∫ x in Icc u.b 1, (bare u.b (u.Y + Borel.both u.P u.Y) (u.pT + u.eta) x)^2

theorem atom_power (b : ℝ) (f g : Test) :
    Shares.power (contours Zero.profiles b f g) = ∫ x in Icc b 1, (bare b f g x)^2 := by
  rw [← integral_indicator measurableSet_Icc]
  simp [Shares.power,Fin.sum_univ_two,contours,Spectral.weight,Factor.apply,spread,
    Zero.profiles,Zero.N,Zero.atom,Zero.empty]
  apply integral_congr_ae
  filter_upwards with x
  by_cases a : x ∈ Icc b 1
  · simp [indicator_of_mem a,bare]
  simp [indicator_of_notMem a]

theorem negative_zero : negative 0 = 0 := by
  obtain ⟨s,t,E⟩ := (Worst.maximum 0).1
  rwa [(read _).map_zero,neg_zero] at E

structure Input (u : Front) : Prop where
  response : Equation u
  curvature : 2.301765 ≤ V₂ u
  third : |C u| ≤ 12.750071
  norm : N₂ u ≤ (22.747:ℝ)^2

variable {B : Source} {u : Front} (t : B.Ready) (d : Domain B u) (h : u.V = 0)
include t d h

theorem prices (i : Input u) : u.Prices Zero.profiles := by
  refine ⟨fun g ↦ (g h).elim,fun g ↦ (g h).elim,?_,?_⟩
  · rw [Front.loF,Front.hiF,d.flat h,d.flat h,atom_power,forcePrice,ite_eq_left h]
    exact i.norm
  · rw [Front.balance,debt_null d h t i.response,(read _).map_zero,negative_zero,
      zero_div,sub_zero,sub_zero]
    exact floor t d h i.curvature i.third

end AtZero
end Ruler170.Affine
#print axioms Ruler170.Affine.AtZero.prices
