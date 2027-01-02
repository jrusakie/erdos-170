module

public import Ruler170.FormLines

/-!
# Moving a signed profile through the two lines
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares

variable {f : ℝ → ℝ} (a : Signal f) (W : Test) (m : Factor)

include a

theorem factor_dif :
    m.apply (dif f W.val) = dif (m.apply f) W.val := by
  funext x
  have P := (a.smeared m.pos).first
  have N := (a.smeared m.neg).first
  rw [Factor.apply,Pi.sub_apply,spread_dif a W,spread_dif a W]
  simp only [dif,Factor.apply,Pi.sub_apply,sub_mul]
  have e : Good (fun y ↦ W.val (x-y)) := (good W).comp (measurable_const.sub measurable_id)
  exact (integral_sub (Borel.product P ⟨_,e⟩) (Borel.product N ⟨_,e⟩)).symm

theorem factor_lin (even : m.pos.map Neg.neg = m.pos ∧ m.neg.map Neg.neg = m.neg) :
    m.apply (lin f W.val) = lin (m.apply f) W.val := by
  funext x
  have P := (a.smeared m.pos).first
  have N := (a.smeared m.neg).first
  rw [Factor.apply,Pi.sub_apply,spread_lin a W _ _ even.1,spread_lin a W _ _ even.2]
  simp only [lin,Factor.apply,Pi.sub_apply,sub_mul]
  have e : Good (fun y ↦ W.val (x+y)) := (good W).comp (measurable_const.add measurable_id)
  exact (integral_sub (Borel.product P ⟨_,e⟩) (Borel.product N ⟨_,e⟩)).symm

omit a in
theorem commute (μ : Measure ℝ) [IsFiniteMeasure μ] (ν : X) (W : Test) :
    mean μ (right ν W) = right ν (mean μ W) := by
  obtain ⟨ρ,τ,i,j,rfl⟩ := difference ν
  have r (q : Test) : right (lift ρ-lift τ) q = mean ρ q - mean τ q := rfl
  rw [r,r,Means.sub,Means.exchange μ ρ,Means.exchange μ τ]

theorem switch (g : Test) (b : Integrable g.val) (c : Integrable W.val) :
    read g (corr (signed f a.first) (signed W.val c)) =
      dot g.val (lin f W.val) := by
  have I : Integrable (Function.uncurry (fun y x ↦ f y * g.val x * W.val (x+y)))
      (volume.prod volume) := by
    obtain ⟨C,e⟩ := (good W).bdd
    exact (a.first.mul_prod b).mul_bdd (c := C)
      ((good W).meas.comp (measurable_snd.add measurable_fst)).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (e _))
  rw [← read_left,signed_read,dot]
  calc
    _ = ∫ y, ∫ x, f y * g.val x * W.val (x+y) := by
      apply integral_congr_ae
      filter_upwards with y
      rw [← first_at g W c]
      simp only [dot,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      change f y * (g.val x * W.val (x- -y)) = _
      rw [sub_neg_eq_add,mul_assoc]
    _ = _ := by
      rw [integral_integral_swap I]
      apply integral_congr_ae
      filter_upwards with x
      rw [lin,← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

end Ruler170.Forms
#print axioms Ruler170.Forms.switch
