module

public import Ruler170.ArchShape
public import Ruler170.ArchPhase

/-! # The shifted arch charges the correlation at positive lags -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Harmonic
open SparseRulers Ruler170.Dual Ruler170.Borel

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {w g a z : ℝ}

theorem one_side (hf : Feasible μ) {f : ℝ → ℝ} (m : Good f) (zero : ∀ t ≤ 0, f t = 0) :
    (∫ x, f x ∂fold μ) = 2*∫ x, f x ∂slack μ := by
  have E (t : ℝ) : f |t| = f t + f (-t) := by
    rcases le_total 0 t with l|l
    · rw [abs_of_nonneg l,zero _ (neg_nonpos.mpr l),add_zero]
    rw [abs_of_nonpos l,zero _ l,zero_add]
  have F : (∫ t, f (-t) ∂slack μ) = ∫ t, f t ∂slack μ := by
    rw [← integral_map measurable_neg.aemeasurable m.meas.aestronglyMeasurable,slack_even hf]
  rw [fold, integral_map (by fun_prop) m.meas.aestronglyMeasurable]
  simp_rw [E]
  have I : Integrable (fun x ↦ f (-x)) (slack μ) := (m.comp measurable_neg).integrable _
  rw [integral_add (m.integrable _) I,F,two_mul]

namespace Arch
variable (h : Arch w g a z)
include h

theorem upper (hf : Feasible μ) {b : ℝ} (k : b ∈ Icc 0 a) :
    (∫ t, arch w g (t-(z-b)) ∂correlation μ) ≤
      price w g a z + (∫ t, sharp w g a z t ∂fold μ)/2 := by
  have p := arch_good w g (z-b)
  have E := one_side hf p (by
    intro t ht
    apply ite_eq_right
    intro i
    linarith only [(abs_lt.mp i).1,k.2,h.start,ht])
  have M : (∫ t, arch w g (t-(z-b)) ∂fold μ) ≤ ∫ t, sharp w g a z t ∂fold μ := by
    apply integral_mono (p.integrable _) ((sharp_good w g a z).integrable _)
    intro t
    change arch w g (t-(z-b)) ≤ _
    rw [show t-(z-b) = t-z+b by ring]
    exact h.envelope k t
  have q : z-b ∈ Icc (z-a) z := ⟨by linarith [k.2],by linarith [k.1]⟩
  rw [← balance hf,integral_add_measure (p.integrable _) (p.integrable _)]
  linarith only [M,E,h.volume_bound q]

theorem slice_bound (s : ∀ᵐ x ∂ν, x ∈ Icc 0 a) {b : ℝ} (k : b ∈ Icc 0 a)
    (eq : ∀ u, project ν w (coord w u) = √(power ν w)*cos (w*(u-b))) (y : ℝ) :
    √(power ν w)*arch w g (y-z) ≤ ∫ x, arch w g (y-x-(z-b)) ∂ν := by
  by_cases i : |y-z| < g
  · have R : (∫ x, cos (w*(y-x-(z-b))) ∂ν) = √(power ν w)*arch w g (y-z) := by
      have A (x : ℝ) : cos (w*(y-x-(z-b))) = cos (w*(x-1/2)-coord w (y-(z-b))) := by
        rw [← cos_neg]
        congr 1
        unfold coord
        ring
      simp_rw [A]
      rw [projected,eq,show y-(z-b)-b = y-z by ring,arch,ite_eq_left i]
    rw [← R]
    have F : Good (fun x ↦ cos (w*(y-x-(z-b)))) := ⟨by fun_prop,1,fun _ ↦ abs_cos_le_one _⟩
    have P : Good (arch w g) := ⟨arch_meas w g,1,arch_abs w g⟩
    have I : Integrable (fun x ↦ arch w g (y-x-(z-b))) ν :=
      (P.comp (by fun_prop : Measurable fun x : ℝ ↦ y-x-(z-b))).integrable _
    refine integral_mono_ae (F.integrable _) I ?_
    filter_upwards [s] with x hx
    apply h.lower
    obtain ⟨l,u⟩ := abs_lt.mp i
    rw [abs_le]
    constructor <;> linarith only [l,u,hx.1,hx.2,k.1,k.2,h.span]
  rw [arch,ite_eq_right i,mul_zero]
  exact integral_nonneg (fun _ ↦ h.nn _)

theorem charge (hf : Feasible μ) (r : ν ≤ μ) (s : ∀ᵐ x ∂ν, x ∈ Icc 0 a) :
    √(power ν w)*(∫ y, arch w g (y-z) ∂μ) ≤
      price w g a z + (∫ t, sharp w g a z t ∂fold μ)/2 := by
  have e : w*a < π := by linarith only [mul_lt_mul_of_pos_left h.span h.pos,h.period]
  obtain ⟨b,k,eq⟩ := narrow s h.cut.le h.pos e
  have F : mixed ν μ ≤ correlation μ := map_mono (prod_mono r le_rfl) (by fun_prop)
  have G := arch_good w g (z-b)
  have W := integral_mono_measure F (ae_of_all _ (fun t ↦ h.nn (t-(z-b)))) (G.integrable _)
  have i := Ruler170.Borel.integrable ν μ ⟨_,G⟩
  apply le_trans _ (W.trans (h.upper hf k))
  rw [mixed,integral_map (by fun_prop) G.meas.aestronglyMeasurable,integral_prod_symm _ i,
    ← integral_const_mul]
  exact integral_mono (((arch_good w g z).integrable μ).const_mul _) i.integral_prod_right
    (h.slice_bound s k eq)

end Arch
end Ruler170.Harmonic
#print axioms Ruler170.Harmonic.Arch.charge
