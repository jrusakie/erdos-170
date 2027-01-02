module

public import Ruler170.NearAxis

/-! Altura de la aproximación sobre cada intervalo abierto y en los nudos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace NearPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact

open RawPrice


open Jets

def scaledAxis (p q : Vec) : Vec :=
  Enclose.add (Enclose.mul 43437619575 p) (Enclose.mul (-8494467828) q)

def fixedCheck (l r : ℕ) (p : Vec) (z : ℤ) :=
  decide (l < r) && good (transform l r (Enclose.add [z] p)).2 &&
    good (transform l r (Enclose.add [z] (Enclose.mul (-1) p))).2

theorem fixedCheck.correct {l r : ℕ} {p : Vec} {z : ℤ}
    (h : fixedCheck l r p z = true) {x : ℝ} (m : x ∈ Icc (site l) (site r)) :
    |Enclose.eval p x| ≤ z := by
  simp only [fixedCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  have E := transformed h.1.1 h.1.2 m
  have F := transformed h.1.1 h.2 m
  norm_num [Enclose.eval_add,Enclose.eval,Enclose.eval_mul] at E F
  rw [abs_le]
  constructor <;> linarith only [E,F]

theorem height_aux {p q : Vec} {l r : ℕ}
    (h : fixedCheck l r (scaledAxis p q) (256*10^19) = true)
    {x : ℝ} (m : x ∈ Icc (site l) (site r)) :
    |43.437619575 * ev p x + -8.494467828 * ev q x| ≤ 2.56 := by
  have H := fixedCheck.correct h m
  norm_num [scaledAxis,Enclose.eval_add,Enclose.eval_mul,abs_le] at H
  norm_num [ev,denom,abs_le]
  constructor <;> linarith only [H.1,H.2]

theorem height (x : ℝ) : |proxy x| ≤ 2.56 := by
  simp only [proxy,project,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Triple.expand]
  have B0 : b₀ ∈ Icc (0.16:ℝ) 0.17 := by norm_num [b₀]
  by_cases a : x ∈ Ioo b₀ (2*b₀)
  · have c : x ∉ Ioo (2*b₀) (1-b₀) := fun h ↦ a.2.not_ge h.1.le
    have d : x ∉ Ioo (1-b₀) 1 := fun h ↦ by linarith only [h.1,B0.2,a.2]
    simp only [indicator_of_mem a,indicator_of_notMem c,indicator_of_notMem d,add_zero]
    refine height_aux (l := 2*knot) (r := 4*knot) (by decide +kernel) ?_
    have E : site (2*knot) = b₀ := by norm_num [site,RawPrice.twice,knot,B,b₀]
    have F : site (4*knot) = 2*b₀ := by norm_num [site,RawPrice.twice,knot,B,b₀]
    rw [E,F]
    exact ⟨a.1.le,a.2.le⟩
  simp only [indicator_of_notMem a,zero_add]
  by_cases c : x ∈ Ioo (2*b₀) (1-b₀)
  · have d : x ∉ Ioo (1-b₀) 1 := fun h ↦ c.2.not_ge h.1.le
    simp only [indicator_of_mem c,indicator_of_notMem d,add_zero]
    refine height_aux (l := 4*knot) (r := 2*(B-knot)) (by decide +kernel) ?_
    have E : site (4*knot) = 2*b₀ := by norm_num [site,RawPrice.twice,knot,B,b₀]
    have F : site (2*(B-knot)) = 1-b₀ := by norm_num [site,RawPrice.twice,knot,B,b₀]
    rw [E,F]
    exact ⟨c.1.le,c.2.le⟩
  simp only [indicator_of_notMem c,zero_add]
  by_cases d : x ∈ Ioo (1-b₀) 1
  · simp only [indicator_of_mem d]
    refine height_aux (l := 2*(B-knot)) (r := 2*B) (by decide +kernel) ?_
    have E : site (2*(B-knot)) = 1-b₀ := by norm_num [site,RawPrice.twice,knot,B,b₀]
    have F : site (2*B) = 1 := by norm_num [site,RawPrice.twice,B]
    rw [E,F]
    exact ⟨d.1.le,d.2.le⟩
  norm_num [indicator_of_notMem d]

end NearPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @NearPrice.fixedCheck.correct
#check @NearPrice.height
#print axioms NearPrice.fixedCheck.correct
#print axioms NearPrice.height
