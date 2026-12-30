module

public import Ruler170.ReferenceMeasure
public import Ruler170.QuinticIntegral
public import Ruler170.Limit

/-!
# An unconditional estimate from the polynomial of the window

Rescale by the square root of the verified positive level. In particular
this example uses neither a solution of the integral equations nor an
assumption about the minimizer.
-/

@[expose] public section
open Real MeasureTheory Set SparseRulers.Reference
noncomputable section

namespace Ruler170.Profile.Trial

variable {a d : ℝ} {h : ℝ → ℝ}

theorem symm_level (T : Trial a h) (lower : ∀ t ∈ Icc (0:ℝ) 1, d ≤ a*h t + phi h t)
    (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : d ≤ a*h t + a*h (-t) + phi h t := by
  rcases le_total 0 t with l|l
  · linarith only [lower t ⟨l,ht.2⟩,mul_nonneg T.atom (T.nonneg (-t))]
  have z := lower (-t) ⟨neg_nonneg.mpr l,by linarith only [ht.1]⟩
  rw [phi_even] at z
  linarith only [z,mul_nonneg T.atom (T.nonneg t)]

theorem phi_scale (c t : ℝ) : phi (c • h) t = c^2 * phi h t := by
  rw [phi,phi,← integral_const_mul]
  congr 1
  funext x
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem sufficient (T : Trial a h) (hd : 0 < d)
    (lower : ∀ t ∈ Icc (0:ℝ) 1, d ≤ a*h t + phi h t) :
    rulerConstant^2 ≤ (a + ∫ x, h x)^2/d := by
  let c := (√d)⁻¹
  have cz : 0 ≤ c := by unfold c; positivity
  have cf : c^2*d = 1 := by rw [show c = (√d)⁻¹ from rfl,inv_pow,sq_sqrt hd.le,inv_mul_cancel₀ hd.ne']
  have U : Trial (c*a) (c • h) :=
    ⟨mul_nonneg cz T.atom,T.piece.smul _,fun x ↦ mul_nonneg cz (T.nonneg x)⟩
  have F : SparseRulers.Feasible (measure (c*a) (c • h)) := by
    refine U.feasible (fun t ht ↦ ?_)
    have key := mul_le_mul_of_nonneg_left (T.symm_level lower t ht) (sq_nonneg c)
    rw [cf] at key
    rw [phi_scale]
    simp only [Pi.smul_apply,smul_eq_mul]
    linarith only [key]
  have : IsFiniteMeasure (measure (c*a) (c • h)) := U.finite
  have hi := rulerConstant_le_mass _ F
  rw [U.mass] at hi
  simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,← mul_add] at hi
  have nonneg : 0 ≤ rulerConstant := le_trans zero_le_one one_le_rulerConstant
  refine (pow_le_pow_left₀ nonneg hi 2).trans_eq ?_
  rw [mul_pow,show c = (√d)⁻¹ from rfl,inv_pow,sq_sqrt hd.le,div_eq_inv_mul]

end Ruler170.Profile.Trial

namespace Erdos170
open Ruler170 Ruler170.Quintic

/-- This witness is the rough model on the first page, cut off at 1. -/
theorem erdos170.quintic :
    (∀ x ∈ Icc (0:ℝ) 1, g x = Stationary.model x) ∧
    (∀ t ∈ Icc (0:ℝ) 1, 0.999899 ≤ 0.6266*g t + phi g t) ∧
    erdos170.answer^2 ≤ (243921007760329788419/156250000000000000000)^2/0.999899 ∧
    erdos170.answer^2 < 2.4373 := by
  have T : Profile.Trial a g := ⟨by norm_num [a],piece,fun x ↦ (range_g x).1⟩
  have h := T.sufficient (d := level) (by norm_num [level]) (fun _ ht ↦ coverage ht)
  rw [Quintic.mass,level] at h
  rw [erdos170.answer,value_eq]
  exact ⟨fun _ hx ↦ on_window hx.2,fun _ ht ↦ coverage ht,h,h.trans_lt (by norm_num)⟩

end Erdos170
#print axioms Ruler170.Profile.Trial.sufficient
#print axioms Erdos170.erdos170.quintic
