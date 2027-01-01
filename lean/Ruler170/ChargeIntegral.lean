module

public import Ruler170.LowProjection

/-!
# Weighted comparison for the directed autocorrelation

The free threshold is reduced to 0.16 by positivity. Both translated
weights contribute to the row integral, hence its bound is twice the
coefficient in ChargeBound. No division by a vanishing weight is used.
-/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Spectral.Schur

def I := Icc (0.105 : ℝ) 1.055
def J := Icc (0.33 : ℝ) 0.83

def bump (x : ℝ) := J.indicator (fun _ ↦ (1:ℝ)/8) x
def φ (x : ℝ) := I.indicator (fun _ ↦ (1:ℝ)) x + bump x
def g (f : ℝ → ℝ) (x : ℝ) := f x ^ 2 / (1 + bump x)

def row (x : ℝ) :=
  ∫ z, exp (-2*z) * (φ (x+z) + φ (x-z)) ∂Split.base 0.16

def RowBound : Prop := ∀ x ∈ I, row x ≤ 0.3164 * φ x

theorem bump_meas : Measurable bump := measurable_const.indicator measurableSet_Icc

theorem φ_meas : Measurable φ :=
  (measurable_const.indicator measurableSet_Icc).add bump_meas

theorem bump_range (x : ℝ) : 0 ≤ bump x ∧ bump x ≤ 1/8 := by
  by_cases h : x ∈ J
  · rw [bump,indicator_of_mem h]
    norm_num
  rw [bump,indicator_of_notMem h]
  norm_num

theorem φ_range (x : ℝ) : 0 ≤ φ x ∧ φ x ≤ 9/8 := by
  obtain ⟨l,r⟩ := bump_range x
  by_cases h : x ∈ I
  · rw [φ,indicator_of_mem h]
    constructor <;> linarith only [l,r]
  rw [φ,indicator_of_notMem h,zero_add]
  exact ⟨l,r.trans (by norm_num)⟩

theorem φ_norm (x : ℝ) : ‖φ x‖ ≤ 9/8 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (φ_range x).1]
  exact (φ_range x).2

variable {f : ℝ → ℝ}

theorem g_range (f : ℝ → ℝ) (x : ℝ) : 0 ≤ g f x ∧ g f x ≤ f x ^ 2 := by
  have E : 1 ≤ 1 + bump x := le_add_of_nonneg_right (bump_range x).1
  exact ⟨div_nonneg (sq_nonneg _) (zero_le_one.trans E),
    div_le_self (sq_nonneg _) E⟩

theorem g_int (h : Signal f) : Integrable (g f) := by
  have m : Measurable (g f) :=
    (h.good.meas.pow_const 2).div (measurable_const.add bump_meas)
  refine Integrable.mono' h.regular.second m.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (g_range f x).1]
  exact (g_range f x).2

theorem g_mul (off : ∀ x ∉ I, f x = 0) (x : ℝ) : g f x * φ x = f x ^ 2 := by
  by_cases h : x ∈ I
  · rw [φ,indicator_of_mem h,g]
    exact div_mul_cancel₀ _ (by have := (bump_range x).1; positivity)
  simp [g,off x h]

theorem weighted (off : ∀ x ∉ I, f x = 0) (x y : ℝ) :
    2 * (|f x| * |f y|) ≤ g f x * φ y + g f y * φ x := by
  have e : (|f x| * |f y|)^2 = (g f x * φ y) * (g f y * φ x) := by
    rw [mul_pow,sq_abs,sq_abs,← g_mul off x,← g_mul off y]
    ring
  apply le_of_sq_le_sq _ (add_nonneg
    (mul_nonneg (g_range f x).1 (φ_range y).1)
    (mul_nonneg (g_range f y).1 (φ_range x).1))
  rw [mul_pow,e]
  linarith only [sq_nonneg (g f x * φ y - g f y * φ x)]

private theorem shift_int (h : Signal f) (z : ℝ) :
    Integrable (fun x ↦ g f x * φ (x+z)) :=
  (g_int h).mul_bdd (c := 9/8)
    (φ_meas.comp (measurable_id.add measurable_const)).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ φ_norm _)

/-- The change of variable in the second product is on the full real line. -/
theorem lag_bound (h : Signal f) (off : ∀ x ∉ I, f x = 0) (z : ℝ) :
    2 * tested f z ≤ ∫ x, g f x * (exp (-2*z) * (φ (x+z) + φ (x-z))) := by
  have L := shift_int h z
  have R : Integrable (fun x ↦ g f (x+z) * φ x) :=
    ((g_int h).comp_add_right z).mul_bdd (c := 9/8) φ_meas.aestronglyMeasurable
      (ae_of_all _ φ_norm)
  have T : Integrable (fun x ↦ g f x * φ (x-z)) := by
    simpa only [sub_eq_add_neg] using shift_int h (-z)
  have K : Integrable (fun x ↦ |f x| * |f (x+z)|) := by
    simpa only [abs_mul] using (h.product h.good z).abs
  have S : (∫ x, g f (x+z) * φ x) = ∫ y, g f y * φ (y-z) := by
    rw [← integral_add_right_eq_self (fun y ↦ g f y * φ (y-z)) z]
    simp only [add_sub_cancel_right]
  calc
    2 * tested f z = exp (-2*z) * ∫ x, 2 * (|f x| * |f (x+z)|) := by
      rw [tested,autocorr,integral_const_mul,mul_left_comm]
    _ ≤ exp (-2*z) * ∫ x, (g f x * φ (x+z) + g f (x+z) * φ x) :=
      mul_le_mul_of_nonneg_left (integral_mono (K.const_mul _) (L.add R)
        (fun x ↦ weighted off x (x+z))) (exp_pos _).le
    _ = _ := by
      rw [integral_add L R,S,← integral_add L T,← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

theorem joint (h : Signal f) :
    Integrable (Function.uncurry (fun x z ↦ g f x * (exp (-2*z) * (φ (x+z) + φ (x-z)))))
      (volume.prod (Split.base 0.16)) := by
  have E : Integrable (fun z : ℝ ↦ exp (-2*z)) (Split.base 0.16) :=
    Continuous.integrableOn_Icc (by fun_prop)
  have H : Integrable (fun p : ℝ × ℝ ↦ g f p.1 * exp (-2*p.2) *
      (φ (p.1+p.2) + φ (p.1-p.2))) (volume.prod (Split.base 0.16)) :=
    ((g_int h).mul_prod E).mul_bdd (c := 9/8 + 9/8)
      ((φ_meas.comp (measurable_fst.add measurable_snd)).add
        (φ_meas.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ (norm_add_le _ _).trans (add_le_add (φ_norm _) (φ_norm _)))
  simp only [mul_assoc] at H
  exact H

theorem at_minimum (rows : RowBound) (h : Signal f) (off : ∀ x ∉ I, f x = 0) :
    (∫ z, tested f z ∂Split.base 0.16) ≤ 0.1582 * weight f := by
  have H := joint h
  have e : 2 * (∫ z, tested f z ∂Split.base 0.16) ≤ 0.3164 * weight f := by
    calc
      _ = ∫ z, 2 * tested f z ∂Split.base 0.16 := (integral_const_mul ..).symm
      _ ≤ ∫ z, ∫ x, g f x * (exp (-2*z) * (φ (x+z) + φ (x-z))) ∂volume ∂Split.base 0.16 :=
        integral_mono ((tested_int h.regular h.good _).const_mul _) H.integral_prod_right
          (lag_bound h off)
      _ = ∫ x, ∫ z, g f x * (exp (-2*z) * (φ (x+z) + φ (x-z))) ∂Split.base 0.16 ∂volume :=
        (integral_integral_swap H).symm
      _ ≤ ∫ x, 0.3164 * f x ^ 2 := by
        refine integral_mono H.integral_prod_left (h.regular.second.const_mul _) ?_
        intro x
        change (∫ z, g f x * (exp (-2*z) * (φ (x+z) + φ (x-z))) ∂Split.base 0.16) ≤
          0.3164 * f x ^ 2
        rw [integral_const_mul]
        change g f x * row x ≤ 0.3164 * f x ^ 2
        by_cases hx : x ∈ I
        · exact (mul_le_mul_of_nonneg_left (rows x hx) (g_range f x).1).trans_eq
            (by rw [mul_left_comm,g_mul off])
        simp [g,off x hx]
      _ = _ := by rw [integral_const_mul,weight]
  linarith only [e]

theorem charge_of_rows (rows : RowBound) : ChargeBound := by
  intro b hb f h off
  have H : ∀ x ∉ I, f x = 0 := fun x hx ↦ off x fun u ↦
    hx ⟨by linarith only [u.1,hb],u.2⟩
  have N (z : ℝ) : 0 ≤ tested f z :=
    mul_nonneg (exp_pos _).le (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have M : Split.base b ≤ Split.base 0.16 :=
    Measure.restrict_mono (Icc_subset_Icc hb le_rfl) le_rfl
  exact (integral_mono_measure M (ae_of_all _ N) (tested_int h.regular h.good _)).trans
    (at_minimum rows h H)

end Ruler170.Spectral.Schur

#check @Ruler170.Spectral.Schur.charge_of_rows
#print axioms Ruler170.Spectral.Schur.g_mul
#print axioms Ruler170.Spectral.Schur.weighted
#print axioms Ruler170.Spectral.Schur.lag_bound
#print axioms Ruler170.Spectral.Schur.joint
#print axioms Ruler170.Spectral.Schur.at_minimum
#print axioms Ruler170.Spectral.Schur.charge_of_rows
