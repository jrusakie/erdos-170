module

public import Ruler170.CylinderEndcaps
public import Ruler170.RigidResult

/-! La rigidez excluye la coincidencia exacta con una regla finita,
incluido el caso en que el producto por la raíz resulte entero. -/

@[expose] public section
open Real MeasureTheory Measure Set
open scoped ENNReal NNReal
noncomputable section
namespace Ruler170.Cylinder
open Erdos170 Stationary Focus.Lite Exact

theorem atomic {a : ℝ} (ha : 0 < a) (h : ℝ → ℝ) (x : ℝ) :
    (Profile.measure a h).real {x} = if x = 0 then a else 0 := by
  have H : volume.withDensity (Profile.density h) {x} = 0 :=
    (withDensity_absolutelyContinuous _ _ (measure_singleton x))
  rw [measureReal_def,Profile.measure,add_apply,H,add_zero,smul_apply,
    dirac_apply' _ (measurableSet_singleton x)]
  by_cases k : x = 0
  · subst x
    simp [Real.coe_toNNReal _ ha.le]
  simp [k,Ne.symm k]

theorem mirror_atom (μ : Measure ℝ) : (Reduction.reflect μ).real {0} = μ.real {1} := by
  rw [Reduction.reflect,measureReal_def,measureReal_def,
    map_apply (by fun_prop) (measurableSet_singleton (0:ℝ))]
  congr 2
  ext x
  change 1 - x = 0 ↔ x = 1
  exact sub_eq_zero.trans eq_comm

theorem different {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w) (n : ℕ) :
    Tip.price (√((n:ℝ)+1)) < a := by
  have P := Enclose.verified_residuals.narrow.toTables.narrow S
  have H : 1 ≤ √((n:ℝ)+1) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simp)
  have E : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
  apply lt_of_le_of_lt (b:=(1:ℝ)/2) _ (by linarith only [P.1])
  exact one_div_le_one_div_of_le (by norm_num)
    (E.trans (le_mul_of_one_le_right (Real.exp_pos _).le H))

theorem strict (c : Closed initPage) (n : ℕ) :
    Short.answer * √((n:ℝ)+1) + 1/exp 1 < (F n:ℝ)+1 := by
  obtain ⟨μ,fin,hf,hz,hm⟩ := Tip.single_min n
  have L := erdos170.marked_lower (to_five c) μ fin hf
  suffices Short.answer ≠ μ.real (Icc 0 1) by
    have H := (lt_div_iff₀ (by positivity : 0 < √((n:ℝ)+1))).mp
      ((lt_of_le_of_ne L this).trans_le hm)
    linarith only [H]
  intro e
  obtain ⟨a,b,h,w,S,_⟩ := Short.selected
  rcases (erdos170.equality_from_cover c S hf).mp e.symm with rfl|rfl
  · rw [atomic S.1.atom_pos,ite_eq_left rfl] at hz
    exact (different S n).ne hz.symm
  rw [mirror_atom,atomic S.1.atom_pos,ite_eq_right one_ne_zero] at hz
  exact (by unfold Tip.price; positivity : 0 < Tip.price (√((n:ℝ)+1))).ne hz

theorem floor_le (c : Closed initPage) (n : ℕ) :
    ⌊Short.answer * √((n:ℝ)+1) + 1/exp 1⌋₊ ≤ F n := by
  have x : 0 ≤ Short.answer := Short.answer_pos.le
  have Y := (Nat.floor_le (show 0 ≤ Short.answer * √((n:ℝ)+1) + 1/exp 1 by positivity)).trans_lt (strict c n)
  exact Nat.lt_succ_iff.mp (by exact_mod_cast Y)

end Ruler170.Cylinder
#check @Ruler170.Cylinder.strict
#print axioms Ruler170.Cylinder.floor_le
