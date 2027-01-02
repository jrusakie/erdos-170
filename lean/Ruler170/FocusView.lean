module

public import Ruler170.FocusRadius
public import Ruler170.FocusKeys

/-! Transformada sin centrar. El mismo seno en el punto 1 encierra la
integral de Lebesgue para cualquier coeficiente de la columna plegada. -/

@[expose] public section
open Real MeasureTheory Measure Set
namespace Ruler170.Focus
open Ruler170.Harmonic Ruler170.Harmonic.Laplace SparseRulers
namespace Col

def refund (t : Col) (c : ℤ) : ℤ :=
  ((-2*c*t.sine 1001 - 48000*|c|)*(D:ℤ))/((t.p:ℤ)*S)

noncomputable section

def view (μ : Measure ℝ) (t : Col) := ∫ x, t.tone x ∂μ
def shade (μ : Measure ℝ) (t : Col) := ∫ x, Harmonic.score t.rate x ∂fold μ

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {t : Col}

theorem view_eq (μ : Measure ℝ) (t : Col) :
    t.view μ = rot (t.rate/2) * ∫ x, Laplace.centered t.rate x ∂μ := by
  rw [← integral_const_mul,view]
  congr 1
  funext x
  unfold tone Laplace.centered rot
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem view_power (hf : Feasible μ) (t : Col) : ‖t.view μ‖^2 = power μ t.rate := by
  rw [view_eq,norm_mul,rot_norm,one_mul,centered_power hf]

theorem power_eq (hf : Feasible μ) (t : Col) :
    ‖t.view μ‖^2 = box t.rate + t.shade μ := by
  rw [t.view_power hf,exact_power hf]
  rfl

theorem main_fund (hf : Feasible μ) (t : Col) (h : t.check = true) (v : Vec) :
    Fund μ (t.front v.x v.y) (v.lin (t.view μ)) := by
  have i : Integrable t.tone μ :=
    on_segment (mem_ae_iff.mpr hf.1) (by unfold tone rot; fun_prop)
  have x := i.re.const_mul (v.x:ℝ)
  have y := i.im.const_mul (v.y:ℝ)
  refine ⟨_,x.add y,?_,front_ok h v.x v.y⟩
  rw [Vec.lin,view,Pi.add_def,integral_add x y,integral_const_mul,integral_const_mul,
    integral_re i,integral_im i]
  exact le_rfl

theorem side_fund (μ : Measure ℝ) [IsFiniteMeasure μ] (t : Col) (h : t.check = true) (c : ℤ) :
    Fund (fold μ) (t.back c) ((c:ℝ)*t.shade μ) := by
  have e : (fun x ↦ (t.tone x).re) = Harmonic.score t.rate := by
    funext x
    exact Complex.exp_ofReal_mul_I_re _
  have g : (t.back c).Under (fun x ↦ (c:ℝ)*Harmonic.score t.rate x) := by
    simpa only [← e] using back_ok h c
  refine ⟨_,((good_score t.rate).integrable _).const_mul _,?_,g⟩
  rw [shade,integral_const_mul]

theorem refund_le (h : t.check = true) (c : ℤ) :
    (t.refund c:ℝ) ≤ -(c:ℝ)*box t.rate := by
  have p := (fit_rows h).1
  have l : (0:ℝ) < t.p := by exact_mod_cast p
  have r : 0 < t.rate := div_pos l dpos
  have s := sin_sample h (show 1001 < 1003 by decide)
  rw [show node 1001 = 1 by norm_num [node],tone,mul_one,rot,Complex.exp_ofReal_mul_I_im] at s
  have f := mul_le_mul_of_nonneg_left s (abs_nonneg (c:ℝ))
  rw [← abs_mul] at f
  have w := (abs_le.mp f).1
  unfold rate at w
  have g : (0:ℤ) < (t.p:ℤ)*S := by exact_mod_cast Nat.mul_pos p (show 0 < S by decide)
  have b := floor_mul ((-2*c*t.sine 1001-48000*|c|)*(D:ℤ)) g
  change (t.refund c:ℝ)*_ ≤ _ at b
  push_cast at b
  rw [box,ite_eq_right r.ne',rate]
  have z := dpos
  have a := spos
  field_simp
  apply le_of_mul_le_mul_right _ a
  linarith only [b,mul_le_mul_of_nonneg_right w z.le]

end
end Col
end Ruler170.Focus
open Ruler170.Focus
#print axioms Col.power_eq
#print axioms Col.main_fund
#print axioms Col.side_fund
#print axioms Col.refund_le
