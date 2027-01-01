module

public import Ruler170.FocusRaisedTrail

/-! Lectura de un semiplano en un ángulo racional por 32 pasos gaussianos.
El margen incluye el error de ambas coordenadas y conserva la igualdad. -/

@[expose] public section
open Real MeasureTheory Measure Set
namespace Ruler170.Focus
open Ruler170.Harmonic Ruler170.Harmonic.Laplace SparseRulers


def endpointRot (u v : ℕ) : Gaussian := ((Gaussian.mk 0 u).seed (32*v)).steps 32

def accepts (p : Vec) (u v : ℕ) : Bool :=
  let g := endpointRot u v
  decide (0 < v ∧ u ≤ 32*v ∧ 256*(|p.x|+|p.y|) ≤ p.x*g.x+p.y*g.y)

theorem endpointRot_error {u v : ℕ} (a : 0 < v) (b : u ≤ 32*v) :
    ‖(endpointRot u v).val - Gaussian.unit * rot ((u:ℝ)/v)‖ ≤ 256 := by
  let z := Gaussian.mk 0 u
  have t := Gaussian.seed_error z (show 0 < 32*v by positivity)
    (by simpa [Gaussian.weight,z] using (show (u:ℤ) ≤ ((32*v:ℕ):ℤ) by exact_mod_cast b))
  have g : z.val = (u:ℂ)*Complex.I := by apply Complex.ext <;> simp [z]
  have e : z.val / ((32*v:ℕ):ℂ) = (↑((u:ℝ)/v/32):ℂ)*Complex.I := by
    rw [g]
    push_cast
    have d : (v:ℂ) ≠ 0 := by exact_mod_cast a.ne'
    field_simp
  rw [e] at t
  have h := Gaussian.steps_error t (rot_norm ((u:ℝ)/v/32)).le (show 32 ≤ 400 by decide)
  rw [← Complex.exp_nat_mul,show (↑(32:ℕ):ℂ)*(↑((u:ℝ)/v/32)*Complex.I) =
      (↑((u:ℝ)/v):ℂ)*Complex.I by push_cast; ring] at h
  apply h.trans
  norm_num

theorem accepts_ok {p : Vec} {u v : ℕ} (h : accepts p u v = true) :
    0 ≤ p.lin (rot ((u:ℝ)/v)) := by
  simp only [accepts,decide_eq_true_eq] at h
  have e := endpointRot_error h.1 h.2.1
  let q := rot ((u:ℝ)/v)
  let g := endpointRot u v
  have j : 256*(|(p.x:ℝ)|+|(p.y:ℝ)|) ≤ (p.x:ℝ)*g.x+(p.y:ℝ)*g.y := by
    exact_mod_cast h.2.2
  have f : |((g.x:ℝ)-(Gaussian.unit:ℝ)*q.re)| ≤ 256 := by
    simpa only [Complex.sub_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,add_zero,Gaussian.val_x]
      using (Complex.abs_re_le_norm _).trans e
  have k : |((g.y:ℝ)-(Gaussian.unit:ℝ)*q.im)| ≤ 256 := by
    simpa only [Complex.sub_im,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,add_zero,Gaussian.val_y]
      using (Complex.abs_im_le_norm _).trans e
  have fx := mul_le_mul_of_nonneg_left f (abs_nonneg (p.x:ℝ))
  have ky := mul_le_mul_of_nonneg_left k (abs_nonneg (p.y:ℝ))
  rw [← abs_mul] at fx ky
  change 0 ≤ p.lin q
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < Gaussian.unit by exact_mod_cast Gaussian.unit_pos)
  unfold Vec.lin
  linarith only [j,(abs_le.mp fx).2,(abs_le.mp ky).2]

theorem view_phase {μ : Measure ℝ} [IsFiniteMeasure μ] {x : ℝ} {t : Col}
    (hf : Feasible μ) (p : phase μ t.rate x) :
    ∃ r : ℝ, 0 ≤ r ∧ t.view μ = (r:ℂ) * rot (t.rate/2+x) := by
  have i : Integrable (Laplace.centered t.rate) μ :=
    on_segment (mem_ae_iff.mpr hf.1) (by unfold Laplace.centered rot; fun_prop)
  have a : (∫ y, Laplace.centered t.rate y ∂μ).re = re μ t.rate := by
    refine (integral_re i).symm.trans ?_
    apply integral_congr_ae
    filter_upwards with y
    exact Complex.exp_ofReal_mul_I_re _
  have b : (∫ y, Laplace.centered t.rate y ∂μ).im = im μ t.rate := by
    refine (integral_im i).symm.trans ?_
    apply integral_congr_ae
    filter_upwards with y
    exact Complex.exp_ofReal_mul_I_im _
  refine ⟨√(power μ t.rate),Real.sqrt_nonneg _,?_⟩
  have c : (∫ y, Laplace.centered t.rate y ∂μ) = (↑(√(power μ t.rate)):ℂ) * rot x := by
    apply Complex.ext
    · rw [a,Complex.re_ofReal_mul,rot,Complex.exp_ofReal_mul_I_re]
      exact p.1
    · rw [b,Complex.im_ofReal_mul,rot,Complex.exp_ofReal_mul_I_im]
      exact p.2
  rw [Col.view_eq,c]
  unfold rot
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]
  ring

#check @view_phase
#print axioms accepts_ok
#print axioms view_phase
end Ruler170.Focus
