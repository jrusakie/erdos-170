module

public import Ruler170.JointConstants

/-! Integrales de la envolvente cuadrática del retardo en la caja y más allá del primer nudo. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
noncomputable section


def damp (z : ℝ × ℝ) := exp (-4*(z.1+z.2-2*b₀))

def far (z : ℝ × ℝ) := {w : ℝ × ℝ | b₀ ≤ w.2-w.1}.indicator damp z

theorem continuous_int {F : ℝ × ℝ → ℝ} (h : Continuous F) : IntegrableOn F box plane := by
  unfold plane
  exact h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem damp_int : IntegrableOn damp box plane := continuous_int (by unfold damp; fun_prop)

theorem far_int : IntegrableOn far box plane := by
  exact damp_int.indicator (measurableSet_le measurable_const (measurable_snd.sub measurable_fst))

theorem rows {F : ℝ × ℝ → ℝ} (t : IntegrableOn F box plane) :
    (∫ z in box, F z ∂plane) = ∫ x in mesh, ∫ y in mesh, F (x,y) := by
  unfold IntegrableOn box plane at t
  rw [← Measure.prod_restrict] at t
  rw [box,plane,← Measure.prod_restrict,integral_prod _ t]

theorem rows_le {F : ℝ × ℝ → ℝ} {w : ℝ → ℝ} (t : IntegrableOn F box plane)
    (s : Continuous w) (h : ∀ x ∈ mesh, (∫ y in mesh, F (x,y)) ≤ w x) :
    (∫ z in box, F z ∂plane) ≤ ∫ x in mesh, w x := by
  rw [rows t]
  unfold IntegrableOn box plane at t
  rw [← Measure.prod_restrict] at t
  exact setIntegral_mono_on t.integral_prod_left (s.continuousOn.integrableOn_compact isCompact_Icc)
    measurableSet_Icc h

theorem tail (a b k z : ℝ) (p : 0 < k) :
    (∫ y in Icc a b, exp (z-k*y)) ≤ exp (z-k*a)/k := by
  rcases le_or_gt a b with h|h
  · have D (t : ℝ) : HasDerivAt (fun y ↦ -exp (z-k*y)/k) (exp (z-k*t)) t := by
      convert (((((hasDerivAt_id' t).const_mul k).const_sub z).exp.neg.div_const k)) using 1
      field_simp
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ -exp (z-k*y)/k)
        (fun t _ ↦ D t) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [neg_div]; linarith only [div_pos (exp_pos (z-k*b)) p]
  rw [Icc_eq_empty_of_lt h,setIntegral_empty]
  exact (div_pos (exp_pos _) p).le

theorem sliced (x l : ℝ) :
    (∫ y in Icc l roof, damp (x,y)) ≤ exp (8*b₀-4*x-4*l)/4 := by
  simp only [damp,show ∀ y, -4*(x+y-2*b₀) = 8*b₀-4*x-4*y by intro y; ring]
  exact tail l roof 4 _ (by norm_num)

theorem damp_sum : (∫ z in box, damp z ∂plane) ≤ 0.098 := by
  refine (rows_le damp_int (w := fun x ↦ exp (8*b₀-4*x-4*Spectral.origin)/4) (by fun_prop)
    (fun x _ ↦ sliced x Spectral.origin)).trans ?_
  simp_rw [show ∀ x, 8*b₀-4*x-4*Spectral.origin = (8*b₀-4*Spectral.origin)-4*x by intro x; ring]
  rw [integral_div]
  have E := tail Spectral.origin roof 4 (8*b₀-4*Spectral.origin) (by norm_num)
  rw [show 8*b₀-4*Spectral.origin-4*Spectral.origin = 8*(b₀-Spectral.origin) by ring] at E
  change (∫ x in Icc Spectral.origin roof, exp (8*b₀-4*Spectral.origin-4*x)) / 4 ≤ _
  linarith only [E,curve_limit]

theorem far_row {x : ℝ} (t : x ∈ mesh) :
    (∫ y in mesh, far (x,y)) ≤ exp (4*b₀-8*x)/4 := by
  have E : (fun y ↦ far (x,y)) = (Ici (x+b₀)).indicator (fun y ↦ damp (x,y)) := by
    funext y
    simp only [far,indicator,mem_ofPred_eq,mem_Ici,show b₀ ≤ y-x ↔ x+b₀ ≤ y by constructor <;> intro <;> linarith]
  have S : mesh ∩ Ici (x+b₀) = Icc (x+b₀) roof := by
    have H := t.1.trans (le_add_of_nonneg_right Pair.pos.le)
    ext y
    change (Spectral.origin ≤ y ∧ y ≤ roof) ∧ x+b₀ ≤ y ↔ x+b₀ ≤ y ∧ y ≤ roof
    exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨H.trans h.1,h.2⟩,h.1⟩⟩
  rw [E,setIntegral_indicator measurableSet_Ici,S]
  exact (sliced x (x+b₀)).trans_eq (by ring_nf)

theorem far_sum : (∫ z in box, far z ∂plane) ≤ 0.026 := by
  refine (rows_le far_int (w := fun x ↦ exp (4*b₀-8*x)/4) (by fun_prop)
    (fun _ hx ↦ far_row hx)).trans ?_
  rw [integral_div]
  have E := tail Spectral.origin roof 8 (4*b₀) (by norm_num)
  change (∫ x in Icc Spectral.origin roof, exp (4*b₀-8*x)) / 4 ≤ _
  linarith only [E,far_limit]

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @damp_sum
#check @far_sum
#print axioms damp_sum
#print axioms far_sum
