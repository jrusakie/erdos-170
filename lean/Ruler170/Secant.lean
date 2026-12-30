module

public import Ruler170.Multiplier

/-!
# Chord bounds at a moving boundary without differentiation

For nondecreasing f the increment of f² divided by two is bounded by the
increment of f times the later weight. Integrating gives a lower bound from
the terminal strip alone. The same strip gives an upper bound.
-/

@[expose] public section
open MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary

variable {a s r d : ℝ} {f : ℝ → ℝ}

/-- The increment telescopes, including when the step is zero. -/
theorem Piece.telescope (hf : Piece s f) (hd : 0 ≤ d) (hu : s ≤ 1-s-d) :
    (∫ z in Icc s (1-s), f z - f (z-d)) = ∫ z in Icc (1-s-d) (1-s), f z := by
  have shift : (∫ z in Icc s (1-s), f (z-d)) = ∫ z in Icc s (1-s-d), f z := by
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
      ← integral_sub_right_eq_self ((Icc s (1-s-d)).indicator f) d]
    congr 1
    funext z
    by_cases hz : s ≤ z-d
    · by_cases hh : z ≤ 1-s
      · rw [indicator_of_mem (show z ∈ Icc s (1-s) from ⟨by linarith,hh⟩),
          indicator_of_mem (show z-d ∈ Icc s (1-s-d) from ⟨hz,by linarith⟩)]
      · rw [indicator_of_notMem (show z ∉ Icc s (1-s) from fun e ↦ hh e.2),
          indicator_of_notMem (show z-d ∉ Icc s (1-s-d) from fun e ↦ by linarith [e.2])]
    · simp [Set.indicator,hf.off (z-d) (fun e ↦ hz e.1)]
  have split : (∫ z in Icc s (1-s), f z) =
      (∫ z in Icc s (1-s-d), f z) + ∫ z in Ioc (1-s-d) (1-s), f z := by
    rw [← Icc_union_Ioc_eq_Icc hu (sub_le_self _ hd)]
    exact setIntegral_union (by grind) measurableSet_Ioc
      hf.integrable.integrableOn hf.integrable.integrableOn
  rw [integral_sub hf.integrable.integrableOn (hf.integrable.comp_sub_right d).integrableOn,
    shift,split,add_sub_cancel_left,integral_Icc_eq_integral_Ioc]

namespace Candidate

theorem upper (c : Candidate a s f) (x : ℝ) : f x ≤ 1.65 := by
  apply (c.profile.bound x).trans
  rw [div_le_iff₀ c.atom_pos]
  linarith only [(abs_le.mp c.atom).1]

theorem lower (c : Candidate a s f) {x : ℝ} (hx : x ∈ Icc 0.8 1) : 1.57 ≤ f x := by
  have H := (abs_le.mp (c.close 0.8 ⟨by norm_num,by norm_num⟩)).1
  norm_num [model,quintic] at H
  exact le_trans (by linarith only [H] : 1.57 ≤ f 0.8)
    (c.monotone (by norm_num : (0.8:ℝ) ∈ Iic 1) hx.2 hx.1)

theorem square (c : Candidate a s f) : Piece s (fun x ↦ f x^2) := by
  refine ⟨c.measurable.pow_const _,⟨1.75^2,fun x ↦ ?_⟩,fun x hx ↦ ?_⟩
  · rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (c.height x) _
  · simp [c.off x hx]

theorem chord (c : Candidate a s f) (hr : r ∈ axis) (hs : s ≤ r) :
    1.9*(r-s) ≤ f r ∧ f r ≤ 4.5*(r-s) := by
  let d := r-s
  have hd : 0 ≤ d := sub_nonneg.mpr hs
  have us := axis_bounds c.start
  have ur := axis_bounds hr
  have eq : s+d = r := by unfold d; ring
  have low : 0.8 ≤ 1-s-d := by linarith
  have run : s ≤ 1-s-d := by linarith
  have big : s ≤ 1-d := by linarith
  have hi : s+d ≤ 1 := by linarith
  let T := Icc s (1-s)
  let U := Icc (1-s-d) (1-s)
  let P (z : ℝ) := (f z - f (z-d))*f (z+s)
  have ih : IntegrableOn P T := by
    have H : Integrable P := by
      simpa only [P,sub_zero,Pi.sub_apply,sub_mul] using
        (c.profile.prod_integrable 0 s).sub' (c.profile.prod_integrable d s)
    exact H.integrableOn
  have E : (∫ z in T, P z) = a*f r := by
    rw [← c.profile.increment hd (show s ∈ Icc s (1-d) from ⟨le_rfl,big⟩),
      c.boundary,sub_zero,eq]
  have area : volume.real U = d := by
    unfold U
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  have hinc (z) (hz : z ∈ T) : f (z-d) ≤ f z :=
    c.monotone (by change z-d ≤ 1; linarith [hz.2])
      (by change z ≤ 1; linarith [hz.2]) (sub_le_self _ hd)
  have i₂ : Integrable (fun z ↦ f z^2 - f (z-d)^2) :=
    c.square.integrable.sub (c.square.integrable.comp_sub_right d)
  have i₁ : Integrable (fun z ↦ f z - f (z-d)) :=
    c.integrable.sub (c.integrable.comp_sub_right d)
  have il : (1.57:ℝ)^2*d ≤ 2*(a*f r) := by
    have L : (∫ z in U, (1.57:ℝ)^2) ≤ ∫ z in U, f z^2 := by
      refine setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_ne_top)
        c.square.integrable.integrableOn measurableSet_Icc ?_
      intro z hz
      exact pow_le_pow_left₀ (by norm_num)
        (c.lower ⟨low.trans hz.1,by linarith [hz.2]⟩) 2
    rw [setIntegral_const,area,smul_eq_mul,mul_comm] at L
    have H : (∫ z in T, f z^2 - f (z-d)^2) ≤ ∫ z in T, 2 * P z := by
      refine setIntegral_mono_on i₂.integrableOn (ih.const_mul 2) measurableSet_Icc ?_
      intro z hz
      have inc := sub_nonneg.mpr (hinc z hz)
      have late : f z ≤ f (z+s) :=
        c.monotone (by change z ≤ 1; linarith [hz.2])
          (by change z+s ≤ 1; linarith [hz.2]) (by linarith)
      unfold P
      linarith only [mul_le_mul_of_nonneg_left late inc,sq_nonneg (f z - f (z-d))]
    rw [integral_const_mul,E] at H
    exact L.trans ((c.square.telescope hd run).symm.trans_le H)
  have iu : a*f r ≤ 1.65*(d*1.65) := by
    have L : (∫ z in U, f z) ≤ ∫ _z in U, (1.65:ℝ) :=
      setIntegral_mono_on c.integrable.integrableOn (integrableOn_const isCompact_Icc.measure_ne_top)
        measurableSet_Icc (fun z _ ↦ c.upper z)
    rw [setIntegral_const,area,smul_eq_mul] at L
    have H : (∫ z in T, P z) ≤ ∫ z in T, 1.65 * (f z - f (z-d)) := by
      refine setIntegral_mono_on ih (i₁.integrableOn.const_mul _) measurableSet_Icc ?_
      intro z hz
      unfold P
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (c.upper _) (sub_nonneg.mpr (hinc z hz))
    rw [E, integral_const_mul,c.piece.telescope hd run] at H
    exact H.trans (mul_le_mul_of_nonneg_left L (by norm_num))
  have A := abs_le.mp c.atom
  change 1.9*d ≤ f r ∧ f r ≤ 4.5*d
  constructor
  · linarith only [il,hd,mul_le_mul_of_nonneg_right A.2 (c.nonneg r)]
  · linarith only [iu,hd,mul_le_mul_of_nonneg_right A.1 (c.nonneg r)]

end Candidate
end Ruler170.Stationary
#print axioms Ruler170.Stationary.Candidate.chord
