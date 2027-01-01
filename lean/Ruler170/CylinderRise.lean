module

public import Ruler170.CylinderBand

/-! Adición en el extremo derecho. En unidades de celda se toma la
parte positiva de exp(1-e x)-1. La primitiva se empareja con un átomo
de masa 1/e en el extremo contrario. -/

@[expose] public section
open Real MeasureTheory Measure Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace Ruler170.Cylinder.Tip
open Bands Ruler170.Dual SparseRulers

def cut (u : ℝ) := 1-1/u^2
def kink (u : ℝ) := 1-1/(exp 1 * u^2)
def price (u : ℝ) := 1/(exp 1 * u)
def wave (u x : ℝ) := exp (exp 1 * u^2 * (x-1))
def rise (u x : ℝ) := exp 1 * u * wave u x
def bump (u : ℝ) := (Icc (kink u) 1).indicator (fun x ↦ rise u x - u)
def shape (u : ℝ) := (Icc (cut u) 1).indicator (rise u)

variable {u : ℝ}

theorem order (h : 1 ≤ u) : 0 ≤ cut u ∧ cut u ≤ kink u ∧ kink u ≤ 1 := by
  have P : 0 < u := by linarith
  have E : 1 ≤ exp 1 := Real.one_le_exp_iff.mpr zero_le_one
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr ?_),?_,by
    unfold kink; exact sub_le_self _ (by positivity)⟩
  · nlinarith
  unfold cut kink
  exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
    (le_mul_of_one_le_left (sq_nonneg u) E)) _

theorem at_kink (p : 0 < u) : wave u (kink u) = (exp 1)⁻¹ := by
  rw [wave,kink,show exp 1*u^2*(1-1/(exp 1*u^2)-1) = -1 by field_simp; ring,
    Real.exp_neg]

theorem above (p : 0 < u) (x : ℝ) : u ≤ rise u x ↔ kink u ≤ x := by
  calc
    u ≤ rise u x ↔ exp 1 * u * wave u (kink u) ≤ exp 1 * u * wave u x := by
      rw [at_kink p,rise,show exp 1*u*(exp 1)⁻¹ = u by field_simp]
    _ ↔ _ := by
      rw [mul_le_mul_iff_right₀ (by positivity),wave,wave,Real.exp_le_exp,
        mul_le_mul_iff_right₀ (by positivity),sub_le_sub_iff_right]

theorem nonneg (p : 0 < u) (x : ℝ) : 0 ≤ bump u x := by
  by_cases h : x ∈ Icc (kink u) 1
  · rw [bump,indicator_of_mem h]
    exact sub_nonneg.mpr ((above p x).mpr h.1)
  rw [bump,indicator_of_notMem h]

theorem cap (h : 1 ≤ u) : Profile.Trial (price u) (bump u) := by
  have p : 0 < u := by linarith
  obtain ⟨i,j,_⟩ := order h
  refine ⟨by unfold price; positivity,⟨?_,⟨exp 1 * u,?_⟩,?_⟩,nonneg p⟩
  · unfold bump
    exact (by unfold rise wave; fun_prop : Measurable (fun x ↦ rise u x - u)).indicator
      measurableSet_Icc
  · intro x
    rw [abs_of_nonneg (nonneg p x)]
    by_cases q : x ∈ Icc (kink u) 1
    · rw [bump,indicator_of_mem q]
      apply (sub_le_self _ p.le).trans
      apply mul_le_of_le_one_right (by positivity)
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr q.2)
    rw [bump,indicator_of_notMem q]
    positivity
  intro x hx
  exact indicator_of_notMem (fun g : x ∈ Icc (kink u) 1 ↦ hx ⟨(i.trans j).trans g.1,g.2⟩) _

theorem balance (p : 0 < u) {t : ℝ} (h : t ≤ 1) :
    price u * rise u t + u * (∫ x in Icc (0:ℝ) (1-t), rise u (x+t)) = 1 := by
  have K : u * (∫ x in Icc (0:ℝ) (1-t), rise u (x+t)) = wave u (1-t+t)-wave u (0+t) := by
    rw [← integral_const_mul,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (sub_nonneg.mpr h)]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x ↦ wave u (x+t))
      (fun x _ ↦ ?_) ((by unfold rise wave; fun_prop :
        Continuous (fun x ↦ u * rise u (x+t))).intervalIntegrable _ _)
    have D := ((((hasDerivAt_id' x).add_const t).sub_const 1).const_mul
      (exp 1*u^2)).exp
    convert D using 1
    · rfl
    unfold rise wave
    ring
  rw [K,sub_add_cancel,zero_add,show wave u 1 = 1 by simp [wave],
    rise,price]
  field_simp
  ring

theorem cost (h : 1 ≤ u) :
    (Profile.measure (price u) (bump u)).real (Icc 0 1) = (1-1/exp 1)/u := by
  have p : 0 < u := by linarith
  have H := (order h).2.2
  have R : ∫ x in Icc (kink u) 1, rise u x = (1-(exp 1)⁻¹)/u := by
    apply (eq_div_iff p.ne').mpr
    rw [mul_comm,← integral_const_mul,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le H]
    apply Eq.trans (b:=wave u 1-wave u (kink u)) _ (by rw [at_kink p]; simp [wave])
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=wave u) (fun x _ ↦ ?_)
      ((by unfold rise wave; fun_prop : Continuous (fun x ↦ u * rise u x)).intervalIntegrable _ _)
    convert (((hasDerivAt_id' x).sub_const 1).const_mul (exp 1*u^2)).exp using 1
    · rfl
    unfold rise wave
    ring
  rw [(cap h).mass,bump,integral_indicator measurableSet_Icc,
    integral_sub (Continuous.integrableOn_Icc (by unfold rise wave; fun_prop))
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)),R,setIntegral_const,smul_eq_mul,
    Real.volume_real_Icc_of_le H,kink,price]
  field_simp
  ring

end Ruler170.Cylinder.Tip
#print axioms Ruler170.Cylinder.Tip.balance
#print axioms Ruler170.Cylinder.Tip.cost
