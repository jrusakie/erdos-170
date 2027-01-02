module

public import Ruler170.GapTailError

/-! Lectura de la cola por tres primitivas, sin evaluar el dato prolongado. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

open Stationary Stationary.Solution Enclose

def anti (F G : Data) (x : ℝ) :=
  Jets.evalT (primitive (operation false F G)) (Jets.S*Jets.S) x

def tailPrimitive (β t : ℝ) :=
  tip β * (tip β * (t - anti forward dual (1+t)) +
    β*inverse * (anti forward yData (1+t) - anti slope dual (1+t)))

def negativeRow (β t : ℝ) := headMinus β t + tailPrimitive β t

theorem portion (F G : Data) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in Ioc 1 (1+t), approx false F G x) = anti F G (1+t) - anti F G 1 :=
  primitive_diff _ _ (le_add_of_nonneg_right ht)

theorem portion_int (F G : Data) (t : ℝ) :
    IntegrableOn (approx false F G) (Ioc 1 (1+t)) :=
  primitive_int _ _ _ _

theorem charge_int (β t : ℝ) : IntegrableOn (chargeTail β) (Ioc 1 (1+t)) := by
  have C : IntegrableOn (fun _ : ℝ ↦ (1:ℝ)) (Ioc 1 (1+t)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  exact (((C.integrable.sub (portion_int forward dual t)).const_mul (tip β)).add
    (((portion_int forward yData t).integrable.sub (portion_int slope dual t)).const_mul
      (β*inverse))).const_mul (tip β)

theorem portion_eq (β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in Ioc 1 (1+t), chargeTail β x) = tailPrimitive β t - tailPrimitive β 0 := by
  have C : IntegrableOn (fun _ : ℝ ↦ (1:ℝ)) (Ioc 1 (1+t)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have U : IntegrableOn (fun x ↦ 1 - approx false forward dual x) (Ioc 1 (1+t)) :=
    C.integrable.sub (portion_int forward dual t)
  have V : IntegrableOn (fun x ↦ approx false forward yData x - approx false slope dual x)
      (Ioc 1 (1+t)) :=
    (portion_int forward yData t).integrable.sub (portion_int slope dual t)
  unfold chargeTail tailPrimitive
  rw [integral_const_mul,integral_add (U.integrable.const_mul _) (V.integrable.const_mul _),
    integral_const_mul,integral_const_mul,integral_sub C.integrable (portion_int forward dual t),
    integral_sub (portion_int forward yData t) (portion_int slope dual t),
    portion _ _ ht,portion _ _ ht,portion _ _ ht,setIntegral_const,smul_eq_mul,
    Real.volume_real_Ioc_of_le (le_add_of_nonneg_right ht),add_zero]
  ring

theorem negative_table {β t : ℝ} (hb : |β| ≤ 0.01) (ht : t ∈ Icc (0:ℝ) 0.16) :
    |fixedD β (-t) - (negativeRow β t - tailPrimitive β 0)| ≤ 5e-10 := by
  have E := verified_residuals.narrow.toTables
  obtain ⟨a,b,h,w,S⟩ := E.arc.solve
  obtain ⟨g,P⟩ := (E.variation S.1).exists
  let X := (basisOf S P β).adjusted
  let A := 1/a - β/a^2
  have d : |A * (∫ x in Ioc 1 (1+t), X.val x) - ∫ x in Ioc 1 (1+t), chargeTail β x| ≤
      0.16 * 3e-9 := by
    have I : IntegrableOn X.val (Ioc 1 (1+t)) := (Borel.good X).integrable _
    rw [← integral_const_mul,← integral_sub (I.integrable.const_mul _) (charge_int β t),
      ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
      (C := 3e-9) (fun x hx ↦ ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      exact tail_error S P hb ⟨hx.1.le,by linarith only [ht.2,hx.2]⟩
    rw [Real.volume_real_Ioc_of_le (le_add_of_nonneg_right ht.1)]
    linarith only [ht.2]
  rw [portion_eq β ht.1] at d
  have j := backward_table S P (hb.trans (by norm_num : (0.01:ℝ) ≤ 1))
    (ht.2.trans (by norm_num : (0.16:ℝ) ≤ 1))
  rw [fixedD,basis,basis_exists.choose_spec S P,(solution_ends S P β).backward ht,
    adjust_inside,shape_last _ _ _ ⟨by linarith only [S.1.start_pos],le_rfl⟩]
  change |Stationary.corr (h + β • g) (w - β • Yinside S P) t +
    A*(∫ x in Ioc 1 (1+t), X.val x) - _| ≤ _
  rw [negativeRow,abs_le]
  constructor <;> linarith only [abs_le.mp j,abs_le.mp d]

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.portion_eq
#check @Gap.negative_table
#print axioms Gap.portion_eq
#print axioms Gap.negative_table
