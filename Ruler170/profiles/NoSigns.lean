module

public import Profiles.ModeBounds

/-!
# An obstruction using only the first three real cosine moments

Let η be the putative positive remainder after subtracting a real Fourier
square root, in unnormalized units. The three inequalities below are
necessary even after discarding the squared imaginary moments of the law.
The proof tests two nonnegative polynomials on [-1,1].
-/
@[expose] public section
open Real MeasureTheory
namespace Ruler170.Example
noncomputable def T₂ (x : ℝ) := 2*x^2 - 1
noncomputable def T₃ (x : ℝ) := 4*x^3 - 3*x

theorem T₂_cos (x : ℝ) : T₂ (cos x) = cos (2*x) := (cos_two_mul x).symm
theorem T₃_cos (x : ℝ) : T₃ (cos x) = cos (3*x) := (cos_three_mul x).symm

variable {G : Type*} [MeasurableSpace G] (η : Measure G) [IsFiniteMeasure η]
    (f : G → ℝ)

private theorem tests (hf : Measurable f) (hr : ∀ x, |f x| ≤ 1) :
    let w := η.real Set.univ
    let x := ∫ a, f a ∂η
    let y := ∫ a, T₂ (f a) ∂η
    let z := ∫ a, T₃ (f a) ∂η
    x ≤ w ∧ y ≤ w ∧ z ≤ w ∧
      0 ≤ 17/8*w + -3*x + y ∧
      0 ≤ 10*w + 16*x + 8*y + 2*z := by
  let g (a : G) := T₂ (f a)
  let h (a : G) := T₃ (f a)
  have bound (u : G → ℝ) (hu : Measurable u) (hb : ∀ x, |u x| ≤ 1) :
      Integrable u η ∧ (∫ x, u x ∂η) ≤ η.real Set.univ := by
    have hi : Integrable u η := (integrable_const (1:ℝ)).mono'
      hu.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact hb x)
    refine ⟨hi,?_⟩
    have he := integral_mono hi (integrable_const (1:ℝ))
      (show u ≤ fun _ ↦ (1:ℝ) from fun x ↦ (abs_le.mp (hb x)).2)
    simpa using he
  obtain ⟨ix,hx⟩ := bound f hf hr
  have inv (a : G) : cos (arccos (f a)) = f a := cos_arccos (abs_le.mp (hr a)).1 (abs_le.mp (hr a)).2
  obtain ⟨iy,hy⟩ := bound g (by unfold g T₂; fun_prop) (fun a ↦ by
    unfold g
    rw [←inv a,T₂_cos]
    exact abs_cos_le_one _)
  obtain ⟨iz,hz⟩ := bound h (by unfold h T₃; fun_prop) (fun a ↦ by
    unfold h
    rw [←inv a,T₃_cos]
    exact abs_cos_le_one _)
  refine ⟨hx,hy,hz,?_,?_⟩
  · have hi := integrable_const (μ:=η) (17/8:ℝ)
    have pos : 0 ≤ ∫ a, ((17/8:ℝ)+ -3*f a+g a) ∂η := by
      apply integral_nonneg
      intro a
      change 0 ≤ 17/8 + -3*f a + T₂ (f a)
      unfold T₂
      nlinarith only [sq_nonneg (f a-3/4)]
    rw [integral_add (by fun_prop) iy,integral_add hi (ix.const_mul (-3:ℝ)),
      integral_const,smul_eq_mul,integral_const_mul,mul_comm (η.real Set.univ)] at pos
    exact pos
  · have hi := integrable_const (μ:=η) (10:ℝ)
    have pos : 0 ≤ ∫ a, ((10:ℝ)+16*f a+8*g a+2*h a) ∂η := by
      apply integral_nonneg
      intro a
      change 0 ≤ 10+16*f a+8*T₂ (f a)+2*T₃ (f a)
      unfold T₂ T₃
      have hh := mul_nonneg (show 0 ≤ f a+1 by linarith [(abs_le.mp (hr a)).1])
        (sq_nonneg (2*f a+1))
      linarith only [hh]
    rw [integral_add (by fun_prop) (iz.const_mul (2:ℝ)),
      integral_add (by fun_prop) (iy.const_mul (8:ℝ)),integral_add hi (ix.const_mul (16:ℝ)),
      integral_const,smul_eq_mul,integral_const_mul,integral_const_mul,integral_const_mul,
      mul_comm (η.real Set.univ)] at pos
    exact pos

noncomputable def remainderMass :=
  (10001341:ℝ)/6400000 - Real.sqrt ((10001341/6400000:ℝ)^2-2)

theorem mass_small : remainderMass < 9/10 := by
  unfold remainderMass
  rw [sub_lt_comm]
  apply (Real.lt_sqrt (by norm_num)).mpr
  norm_num

theorem no_three_modes {θ : ℝ} (hθ : BestAngle θ) (hm : η.real Set.univ = remainderMass)
    (hf : Measurable f) (hr : ∀ x, |f x| ≤ 1)
    (h₁ : mode θ^2 - 2*sinc θ ≤ (mode θ - ∫ a, f a ∂η)^2)
    (h₂ : mode (2*θ)^2 - 2*sinc (2*θ) ≤ (mode (2*θ) - ∫ a, T₂ (f a) ∂η)^2)
    (h₃ : mode (3*θ)^2 - 2*sinc (3*θ) ≤ (mode (3*θ) - ∫ a, T₃ (f a) ∂η)^2) :
    False := by
  obtain ⟨_,hy,hz,hn,hp⟩ := tests η f hf hr
  have hw := hm.trans_lt mass_small
  obtain ⟨al,au,bl,bu,cl,cu⟩ := moments hθ
  obtain ⟨a,b,c⟩ := barriers hθ
  have h2 : (∫ a, T₂ (f a) ∂η) < 94/1000 := by
    by_contra! h
    have key := sq_le_sq.mpr (show |mode (2*θ) - ∫ a, T₂ (f a) ∂η| ≤ |(630/1000:ℝ)| by
      rw [abs_of_pos (by norm_num : (0:ℝ) < 630/1000),abs_le]
      constructor <;> linarith only [h,hy,hw,bl,bu])
    exact (not_le_of_gt (b.trans_le h₂)) key
  have h3 : (∫ a, T₃ (f a) ∂η) < 155/1000 := by
    by_contra! h
    have key := sq_le_sq.mpr (show |mode (3*θ) - ∫ a, T₃ (f a) ∂η| ≤ |(590/1000:ℝ)| by
      rw [abs_of_pos (by norm_num : (0:ℝ) < 590/1000),abs_le]
      constructor <;> linarith only [h,hz,hw,cl,cu])
    exact (not_le_of_gt (c.trans_le h₃)) key
  have lo : (∫ a, f a ∂η) < 672/1000 := by linarith only [hn,hw,h2]
  have hi : -636/1000 < (∫ a, f a ∂η) := by linarith only [hp,hw,h2,h3]
  have key := sq_le_sq.mpr (show |mode θ - ∫ a, f a ∂η| ≤ |(659/1000:ℝ)| by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 659/1000),abs_le]
    constructor <;> linarith only [lo,hi,al,au])
  exact (not_le_of_gt (a.trans_le h₁)) key

end Ruler170.Example
#print axioms Ruler170.Example.no_three_modes
