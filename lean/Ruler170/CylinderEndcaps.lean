module

public import Ruler170.CylinderMix

/-! Guardar la masa del átomo de reparación. Reutiliza el histograma
de la prueba EPAD v2dery, en la forma de CutMeasure.grid, y el argumento
de CylinderOneAtom. En lugar de perder una marca completa, se pierde
1-1/e. -/

@[expose] public section
open Real MeasureTheory Measure Finset
open scoped ENNReal NNReal
noncomputable section
namespace Ruler170.Cylinder.Tip
open Erdos170 SparseRulers Histogram Bands

theorem ac_zero {ι : Type*} [Fintype ι] (site : ι → ℕ) (g : ℝ) :
    Histogram.base site g {0} = 0 := by
  rw [Histogram.base,_root_.sum_apply]
  refine sum_eq_zero fun i _ ↦ le_antisymm ?_ bot_le
  apply le_trans _ (measure_singleton (μ:=(volume : Measure ℝ)) (0:ℝ)).le
  exact Measure.restrict_le_self _

theorem one_strip {ι : Type*} [Fintype ι] (site : ι → ℕ) {g : ℝ} (i : ι) :
    Histogram.strip g (site i) ≤ Histogram.base site g := by
  intro B
  rw [Histogram.base,_root_.sum_apply]
  exact single_le_sum (f:=fun i ↦ Histogram.strip g (site i) B)
    (fun _ _ ↦ bot_le) (mem_univ i)

theorem stronger {μ ν : Measure ℝ} {a : ℝ≥0} (e : μ ≤ ν) : a • μ ≤ a • ν := by
  intro B
  simp only [smul_apply,ENNReal.smul_def,smul_eq_mul]
  exact mul_le_mul_right (e B) _

theorem single {n : ℕ} {A : Finset ℕ} (a : A ∈ PerfectRulersLengthN n) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ Feasible μ ∧
      μ.real {0} = price (√((n:ℝ)+1)) ∧
      μ.real (Set.Icc 0 1) ≤ ((A.card:ℝ)+(1-1/exp 1))/√((n:ℝ)+1) := by
  let site : A → ℕ := fun i ↦ i.val
  have H : Counts n 1 site := on_ruler a
  obtain ⟨μ,i,G,Q,u,U,L⟩ := grid (by omega : 0 < n+1) (by omega : n < n+1)
    (by decide : 0 < 1) site (fun x ↦ Nat.lt_succ_iff.mpr (H.1 x)) (signed H)
  push_cast at U Q G L
  rw [one_mul,Real.sqrt_div (by norm_num),Real.sqrt_one,one_div,inv_inv] at U
  have usq : (u:ℝ)^2 = (n:ℝ)+1 := by rw [U,Real.sq_sqrt (by positivity)]
  have uh : 1 ≤ (u:ℝ) := by
    rw [U]
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simp)
  have hc : cut u = n/((n:ℝ)+1) := by rw [cut,usq]; field_simp; ring
  have R : u • Bands.endStrip (cut u) ≤ μ := by
    rw [hc,L]
    apply stronger
    have V := one_strip (g:=1/((n:ℝ)+1)) site ⟨n,(endpoints a).2⟩
    change Histogram.strip _ n ≤ _ at V
    have T := tile n
    push_cast at T
    rwa [T] at V
  have F : u • volume.restrict (Set.Icc (0:ℝ) (1/(u:ℝ)^2)) ≤ μ := by
    rw [L,usq]
    apply stronger
    have V := one_strip (g:=1/((n:ℝ)+1)) site ⟨0,(endpoints a).1⟩
    change Histogram.strip _ 0 ≤ _ at V
    simpa [Histogram.strip,Histogram.seg] using V
  have Z : μ.real {0} = 0 := by
    rw [L,measureReal_def,smul_apply,ac_zero,smul_zero,ENNReal.toReal_zero]
  have C := (cap uh).finite
  have P : 0 < price u := by rw [U,price]; positivity
  refine ⟨μ + Profile.measure (price u) (bump u),inferInstance,
    repair uh (by rwa [hc]) F R,?_,?_⟩
  · have D : volume.withDensity (Profile.density (bump u)) {0} = 0 :=
      withDensity_absolutelyContinuous _ _ (measure_singleton (0:ℝ))
    rw [measureReal_add_apply,Z,zero_add,measureReal_def,Profile.measure,add_apply,
      D,add_zero,smul_apply,dirac_apply' _ (measurableSet_singleton (0:ℝ))]
    simp [Real.coe_toNNReal _ P.le,U.symm]
  rw [measureReal_add_apply,cost uh,U,add_div]
  rw [Fintype.card_coe,mul_one] at Q
  exact add_le_add_left Q _

theorem single_min (n : ℕ) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ Feasible μ ∧
      μ.real {0} = price (√((n:ℝ)+1)) ∧
      μ.real (Set.Icc 0 1) ≤ ((F n:ℝ)+(1-1/exp 1))/√((n:ℝ)+1) := by
  have E : F n ∈ (PerfectRulersLengthN n).image Finset.card := min'_mem _ _
  obtain ⟨A,H,M⟩ := mem_image.mp E
  rw [← M]
  exact single H

theorem uniform (n : ℕ) :
    SparseRulers.Reference.rulerConstant * √((n:ℝ)+1) + 1/exp 1 ≤ (F n:ℝ) + 1 := by
  obtain ⟨μ,fin,hf,_,hm⟩ := single_min n
  have H := (le_div_iff₀ (by positivity : 0 < √((n:ℝ)+1))).mp
    ((SparseRulers.Reference.rulerConstant_le_mass μ hf).trans hm)
  linarith only [H]

end Ruler170.Cylinder.Tip
#print axioms Ruler170.Cylinder.Tip.uniform
